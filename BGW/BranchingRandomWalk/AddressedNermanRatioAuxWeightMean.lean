/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxCut
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxRenewal
import BGW.BranchingRandomWalk.AddressedNermanRatioAuxTree
import Mathlib.Probability.Independence.Integration

/-!
# Discounted mass at a finite cut

Enumerating the children of the past parents gives the frontier and all nonroot births
by the cut. This identity is the mass balance used to center the daughter-weight rows.
-/

@[expose] public section

noncomputable section

open BGW.LocallyFinite MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- The discounted mass of a single litter at its parent's birth time. -/
def litterDiscount (r : Reproduction) : ℝ≥0∞ :=
  ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (-r.2 i))

/-- The cut mass balance: the discounted children of the past parents partition into
the coming generation and the nonroot past. -/
theorem tsum_litterDiscount_eq_frontier_add_nonroot {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (t : ℝ) (ω : Ω)
    (hpos : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    (∑' u : bornBy M t ω, ENNReal.ofReal (Real.exp (-M.birthTime ω u)) *
      litterDiscount (M.reproduction u ω)) =
        (∑' u : comingGeneration M t ω, ENNReal.ofReal (Real.exp (-M.birthTime ω u))) +
        ∑' u : {v ∈ bornBy M t ω | v ≠ []}, ENNReal.ofReal (Real.exp (-M.birthTime ω u)) := by
  let P := bornBy M t ω
  let D := comingGeneration M t ω
  let P' := {v ∈ P | v ≠ []}
  let d (u : Address) := ENNReal.ofReal (Real.exp (-M.birthTime ω u))
  let child (p : Σ u : P, Fin (M.reproduction u ω).1) : Address := p.1.val ++ [p.2.val + 1]
  have hchild : Function.Injective child := by
    rintro ⟨⟨u, hu⟩, i⟩ ⟨⟨v, hv⟩, j⟩ h
    have he : u ++ [i.val + 1] = v ++ [j.val + 1] := h
    obtain ⟨rfl, hij⟩ := List.append_inj' he (by simp)
    have : i = j := Fin.ext (by simpa using hij)
    cases this
    rfl
  have hrange : Set.range child = D ∪ P' := by
    ext u
    constructor
    · rintro ⟨⟨v, j⟩, rfl⟩
      have hv : Present (M.tree ω) v.val := v.2.1
      have hdeg := count_eq_degree (fun a => M.reproduction a ω) (M.tree_eq ω ▸ hv)
      have hp : Present (M.tree ω) (child ⟨v, j⟩) := by
        apply (present_snoc _ _ _).mpr
        refine ⟨hv, by omega, ?_⟩
        have hj := j.isLt
        rw [M.tree_eq, hdeg]
        change j.val + 1 ≤ (M.reproduction v ω).1
        omega
      by_cases ht : M.birthTime ω (child ⟨v, j⟩) ≤ t
      · exact Or.inr ⟨⟨hp, ht⟩, by simp [child]⟩
      · exact Or.inl ⟨v, j.val + 1, rfl, hp, v.2.2, lt_of_not_ge ht⟩
    · have step {v : Address} {j : ℕ} (hp : Present (M.tree ω) (v ++ [j]))
          (hv : M.birthTime ω v ≤ t) : v ++ [j] ∈ Set.range child := by
        obtain ⟨hv', hj, hj'⟩ := (present_snoc _ _ _).mp hp
        rw [M.tree_eq, count_eq_degree _ (M.tree_eq ω ▸ hv')] at hj'
        have hi : j - 1 < (M.reproduction v ω).1 := by omega
        refine ⟨⟨⟨v, hv', hv⟩, ⟨j - 1, hi⟩⟩, ?_⟩
        simp [child, Nat.sub_add_cancel hj]
      rintro (⟨v, j, rfl, hp, hv, _⟩ | ⟨⟨hp, ht⟩, hne⟩)
      · exact step hp hv
      · cases u using List.reverseRecOn with
        | nil => exact (hne rfl).elim
        | append_singleton v j =>
          obtain ⟨hp', hj, hj'⟩ := (present_snoc _ _ _).mp hp
          rw [M.tree_eq, count_eq_degree _ (M.tree_eq ω ▸ hp')] at hj'
          have ha := hpos v (j - 1) (by omega)
          have htime : M.birthTime ω v ≤ M.birthTime ω (v ++ [j]) := by
            rw [M.birthTime_eq, M.birthTime_eq, position_snoc]
            exact le_add_of_nonneg_right ha.le
          exact step hp (htime.trans ht)
  have hdis : Disjoint D P' := by
    rw [Set.disjoint_left]
    rintro u ⟨_, _, _, _, _, hu⟩ hv
    exact hu.not_ge hv.1.2
  have he (v : P) (j : Fin (M.reproduction v ω).1) :
      d (child ⟨v, j⟩) = d v * ENNReal.ofReal (Real.exp (-(M.reproduction v ω).2 j)) := by
    simp only [child, d, M.birthTime_eq, position_snoc, Nat.add_sub_cancel, neg_add, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    (∑' u : P, d u * litterDiscount (M.reproduction u ω)) =
        ∑' p : Σ u : P, Fin (M.reproduction u ω).1, d (child p) := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro u
      simp only [he, tsum_fintype, litterDiscount, Finset.mul_sum]
    _ = ∑' u, (D ∪ P').indicator d u := by
      rw [← hchild.tsum_eq (fun u hu => hrange.symm ▸ Set.support_indicator_subset hu)]
      exact tsum_congr fun p => (indicator_of_mem (hrange ▸ mem_range_self p) d).symm
    _ = _ := by
      rw [tsum_subtype D d, tsum_subtype P' d, indicator_union_of_disjoint hdis]
      exact ENNReal.tsum_add

private def discount (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-x))

private theorem measurable_discount : Measurable discount :=
  (measurable_id.neg.exp).ennreal_ofReal

private theorem measurable_litterDiscount : Measurable litterDiscount := by
  exact measurable_activeSum measurable_discount

private def birthTest {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (t : ℝ) (F : ℝ → ℝ≥0∞) (u : Address) (ω : Ω) : ℝ≥0∞ :=
  if u ∈ bornBy M t ω then F (M.birthTime ω u) else 0

private theorem birthTest_eq_comp {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (t : ℝ) (F : ℝ → ℝ≥0∞) (u : Address) :
    birthTest M t F u = (fun p : Bool × ℝ =>
      if p.1 = true ∧ p.2 ≤ t then F p.2 else 0) ∘
        (fun ω => (if Present (M.tree ω) u then true else false, M.birthTime ω u)) := by
  funext ω
  by_cases hu : Present (M.tree ω) u <;> simp [birthTest, bornBy, hu]

private theorem measurable_birthTest_core (t : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fun p : Bool × ℝ => if p.1 = true ∧ p.2 ≤ t then F p.2 else 0) :=
  (hF.comp measurable_snd).ite ((measurableSet_eq_fun measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)) measurable_const

private theorem measurable_birthTest {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (hm : ∀ u, Measurable (M.reproduction u))
    (t : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) (u : Address) :
    Measurable (birthTest M t F u) := by
  rw [birthTest_eq_comp]
  exact (measurable_birthTest_core t hF).comp (measurable_birthData M hm u)

private theorem lintegral_pastTest_mul_litter {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω)
    (hm : ∀ u, Measurable (M.reproduction u)) (hi : iIndepFun M.reproduction M.law)
    (hl : ∀ u, M.law.map (M.reproduction u) = M.law.map (M.reproduction []))
    (t : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) {G : Reproduction → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, ∑' u : Address, birthTest M t F u ω * G (M.reproduction u ω) ∂M.law) =
      (∫⁻ ω, ∑' u : Address, birthTest M t F u ω ∂M.law) *
        (∫⁻ ω, G (M.reproduction [] ω) ∂M.law) := by
  have hmem := measurable_birthTest M hm t hF
  have hmul (u : Address) : Measurable (fun ω => birthTest M t F u ω * G (M.reproduction u ω)) :=
    (hmem u).mul (hG.comp (hm u))
  rw [lintegral_tsum (fun u => (hmul u).aemeasurable),
    lintegral_tsum (fun u => (hmem u).aemeasurable), ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro u
  have h := indepFun_birthData_reproduction M hm hi u
  have hind : IndepFun (birthTest M t F u) (G ∘ M.reproduction u) M.law := by
    rw [birthTest_eq_comp]
    exact h.comp (measurable_birthTest_core t hF) hG
  have hmean : (∫⁻ ω, G (M.reproduction u ω) ∂M.law) =
      ∫⁻ ω, G (M.reproduction [] ω) ∂M.law := by
    rw [← lintegral_map hG (hm u), hl, lintegral_map hG (hm [])]
  change (∫⁻ ω, (birthTest M t F u * (G ∘ M.reproduction u)) ω ∂M.law) = _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hmem u) (hG.comp (hm u)) hind]
  exact congrArg (_ * ·) hmean

private theorem lintegral_root_litterDiscount_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (hm : Measurable (M.reproduction [])) (hint : M.HasReproductionIntensity)
    (hone : M.MalthusianOne) :
    (∫⁻ ω, litterDiscount (M.reproduction [] ω) ∂M.law) = 1 := by
  let L := M.law.map (M.reproduction [])
  let _ : IsProbabilityMeasure L :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hI : intensity L = M.intensity := intensity_eq_of_root_litter M hm hint
  rw [← lintegral_map measurable_litterDiscount hm]
  have h := lintegral_intensity L measurable_discount
  rw [hI] at h
  exact h.symm.trans ((malthusianOne_iff M).mp hone)


private def frontierMass (t : ℝ) (r : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, (cutFrontier t r).indicator (fun v => discount (position 0 r v)) u

private theorem measurable_frontierMass (t : ℝ) : Measurable (frontierMass t) := by
  apply Measurable.tsum
  intro u
  exact (measurable_discount.comp (measurable_position 0 u)).indicator
    (measurableSet_mem_cutFrontier t u)

private theorem pastDiscount_le_count {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) (t : ℝ) {ω : Ω}
    (hp : ∀ u i, i < (M.reproduction u ω).1 → 0 < (M.reproduction u ω).2 i) :
    (∑' u : Address, birthTest M t discount u ω) ≤ M.totalBirths t ω := by
  rw [M.totalBirths_eq]
  apply ENNReal.tsum_le_tsum
  intro u
  change birthTest M t discount u ω ≤ (bornBy M t ω).indicator (fun _ => 1) u
  by_cases hu : u ∈ bornBy M t ω
  · have htime : 0 ≤ M.birthTime ω u := birthTime_nonneg_of_present M hp hu.1
    have hle : discount (M.birthTime ω u) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr htime))
    simpa [birthTest, hu] using hle
  · simp [birthTest, hu]

private theorem lintegral_frontierMass {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (hm : ∀ u, Measurable (M.reproduction u)) (hi : iIndepFun M.reproduction M.law)
    (hl : ∀ u, M.law.map (M.reproduction u) = M.law.map (M.reproduction []))
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hone : M.MalthusianOne)
    (t : ℝ) (ht : 0 ≤ t) (htfin : (∫⁻ ω, M.totalBirths t ω ∂M.law) ≠ ⊤) :
    (∫⁻ ω, frontierMass t (fun u => M.reproduction u ω) ∂M.law) = 1 := by
  let B (ω : Ω) := ∑' u : Address, birthTest M t discount u ω
  let N (ω : Ω) := ∑' u : Address, if u = [] then 0 else birthTest M t discount u ω
  let W (ω : Ω) := frontierMass t (fun u => M.reproduction u ω)
  let C (ω : Ω) :=
    ∑' u : Address, birthTest M t discount u ω * litterDiscount (M.reproduction u ω)
  have hN : Measurable N := Measurable.tsum fun u => by
    by_cases hu : u = []
    · simp [hu]
    · simpa [hu] using measurable_birthTest M hm t measurable_discount u
  have hNfin : (∫⁻ ω, N ω ∂M.law) ≠ ⊤ := by
    refine ne_top_of_le_ne_top htfin (lintegral_mono_ae ?_)
    filter_upwards [(positiveBirths_iff M).mp hpos] with ω hp
    refine (show N ω ≤ B ω from ENNReal.tsum_le_tsum fun u => ?_).trans
      (pastDiscount_le_count M t hp)
    split_ifs <;> simp
  have hB (ω : Ω) : B ω = 1 + N ω := by
    have hr : ([] : Address) ∈ bornBy M t ω := ⟨by simp, by simpa [M.birthTime_eq] using ht⟩
    have he (u : Address) : birthTest M t discount u ω =
        ({[]} : Set Address).indicator (fun _ => (1 : ℝ≥0∞)) u +
          (if u = [] then 0 else birthTest M t discount u ω) := by
      by_cases hu : u = []
      · subst u
        simp [birthTest, hr, discount, M.birthTime_eq]
      · simp [hu]
    have hsingle : (∑' u, ({[]} : Set Address).indicator (fun _ => (1 : ℝ≥0∞)) u) = 1 := by
      rw [← tsum_subtype ({[]} : Set Address) (fun _ => (1 : ℝ≥0∞)), ENNReal.tsum_set_one]
      simp
    unfold B N
    rw [(tsum_congr he), ENNReal.tsum_add, hsingle]
  have hC : (∫⁻ ω, C ω ∂M.law) = ∫⁻ ω, B ω ∂M.law := by
    unfold C B
    rw [lintegral_pastTest_mul_litter M hm hi hl t measurable_discount measurable_litterDiscount,
      lintegral_root_litterDiscount_eq_one M (hm []) hint hone, mul_one]
  have hmass : C =ᵐ[M.law] fun ω => W ω + N ω := by
    filter_upwards [(positiveBirths_iff M).mp hpos] with ω hp
    have e₁ (u : Address) : birthTest M t discount u ω * litterDiscount (M.reproduction u ω) =
        (bornBy M t ω).indicator
          (fun v => discount (M.birthTime ω v) * litterDiscount (M.reproduction v ω)) u := by
      by_cases hu : u ∈ bornBy M t ω <;> simp [birthTest, hu]
    have e₂ (u : Address) : (if u = [] then 0 else birthTest M t discount u ω) =
        {v ∈ bornBy M t ω | v ≠ []}.indicator (fun v => discount (M.birthTime ω v)) u := by
      by_cases hu : u = [] <;> by_cases hv : u ∈ bornBy M t ω <;>
        simp [birthTest, hu, hv, indicator]
    dsimp only [C, W, N]
    simp_rw [e₁, e₂]
    rw [← tsum_subtype, ← tsum_subtype]
    unfold frontierMass
    rw [cutFrontier_eq_comingGeneration M t ω hp]
    simp_rw [← M.birthTime_eq]
    rw [← tsum_subtype (comingGeneration M t ω)]
    exact tsum_litterDiscount_eq_frontier_add_nonroot M t ω hp
  have he : (∫⁻ ω, W ω ∂M.law) + (∫⁻ ω, N ω ∂M.law) =
      1 + (∫⁻ ω, N ω ∂M.law) := by
    rw [← lintegral_add_right W hN, ← lintegral_congr_ae hmass, hC]
    simp_rw [hB]
    rw [lintegral_add_right _ hN]
    simp
  exact (ENNReal.add_right_inj hNfin).1 (by simpa only [add_comm] using he)

/-- Under the Malthusian normalization the extended frontier weight has mean one
at every fixed age. -/
theorem integral_fieldFrontierWeight_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hone : M.MalthusianOne)
    (t : ℝ) :
    (∫ r, fieldFrontierWeight t r ∂(M.law.map (fun ω u => M.reproduction u ω))) = 1 := by
  obtain ⟨hm, hi, hl⟩ := reproduction_laws_of_regular M χ hχ
  have hr : Measurable (fun ω u => M.reproduction u ω) := Measurable.of_eval hm
  have hY : Measurable (fieldFrontierWeight t) :=
    measurable_fieldFrontierWeight.comp (measurable_const.prodMk measurable_id)
  rw [integral_map hr.aemeasurable hY.aestronglyMeasurable]
  by_cases ht : t < 0
  · simp [fieldFrontierWeight, ht]
  let W (ω : Ω) := frontierMass t (fun u => M.reproduction u ω)
  have hW : Measurable W := (measurable_frontierMass t).comp hr
  have hmean : (∫⁻ ω, W ω ∂M.law) = 1 :=
    lintegral_frontierMass M hm hi hl hint hpos hone t (le_of_not_gt ht)
      (lintegral_totalBirths_ne_top_of_regular M hint hpos hone χ hχ t)
  have hfinite := ae_finite_births_of_regular M hint hpos hone χ hχ
  have he : (fun ω => fieldFrontierWeight t (fun u => M.reproduction u ω)) =ᵐ[M.law]
      fun ω => (W ω).toReal := by
    filter_upwards [(positiveBirths_iff M).mp hpos, hfinite] with ω hp hf
    let r : ReproductionField := fun u => M.reproduction u ω
    let D := cutFrontier t r
    have hfD : D.Finite := by
      rw [show D = comingGeneration M t ω from cutFrontier_eq_comingGeneration M t ω hp]
      exact finite_comingGeneration M t ω (hf t)
    let f := D.indicator fun v => Real.exp (-position 0 r v)
    have hsum : Summable f :=
      summable_of_hasFiniteSupport (hfD.subset (support_indicator_subset ..))
    have hf₀ (u : Address) : 0 ≤ f u := indicator_nonneg (fun _ _ => Real.exp_nonneg _) _
    have e (u : Address) : D.indicator (fun v => discount (position 0 r v)) u =
        ENNReal.ofReal (f u) := by
      by_cases hu : u ∈ D <;> simp [f, discount, hu]
    simp only [fieldFrontierWeight, ht, ite_false, W, frontierMass]
    change (∑' u, f u) = (∑' u, D.indicator (fun v => discount (position 0 r v)) u).toReal
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf₀ hsum, ENNReal.toReal_ofReal (tsum_nonneg hf₀)]
  rw [integral_congr_ae he, integral_toReal hW.aemeasurable, hmean, ENNReal.toReal_one]
  exact ae_lt_top' hW.aemeasurable (by simp [hmean])

/-- The number of children attached to the observed past of the raw cut. -/
def cutLitterCount (b : ℝ) (r : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, (cutPast b r).indicator (fun v => ((r v).1 : ℝ≥0∞)) u

private theorem measurable_cutLitterCount (b : ℝ) : Measurable (cutLitterCount b) :=
  Measurable.tsum fun u =>
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp
      (measurable_fst.comp (measurable_pi_apply u))).indicator (measurableSet_mem_cutPast b u)

/-- One plus the number of children of the vertices born by the fixed horizon. If that count is
infinite, `ENNReal.toReal` is zero and hence this envelope evaluates to one. -/
def frontierEnvelope (b : ℝ) (r : ReproductionField) : ℝ :=
  1 + (cutLitterCount b r).toReal

/-- The common envelope for finite-horizon frontier scores is measurable. -/
theorem measurable_frontierEnvelope (b : ℝ) : Measurable (frontierEnvelope b) :=
  measurable_const.add (measurable_cutLitterCount b).ennreal_toReal

/-- The envelope is nonnegative everywhere. -/
theorem frontierEnvelope_nonneg (b : ℝ) (r : ReproductionField) : 0 ≤ frontierEnvelope b r :=
  add_nonneg zero_le_one ENNReal.toReal_nonneg

/-- Under finite expected litter size, the finite-horizon frontier envelope is integrable. -/
theorem integrable_frontierEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hone : M.MalthusianOne)
    (hlitter : M.intensity Set.univ ≠ ⊤) (b : ℝ) :
    Integrable (frontierEnvelope b) (M.law.map (fun ω u => M.reproduction u ω)) := by
  let G (r : Reproduction) : ℝ≥0∞ := r.1
  let H (ω : Ω) := cutLitterCount b (fun u => M.reproduction u ω)
  obtain ⟨hm, hi, hl⟩ := reproduction_laws_of_regular M χ hχ
  have hr : Measurable (fun ω u => M.reproduction u ω) := Measurable.of_eval hm
  have hG : Measurable G :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp measurable_fst
  have he : H =ᵐ[M.law]
      fun ω => ∑' u : Address, birthTest M b (fun _ => 1) u ω * G (M.reproduction u ω) := by
    filter_upwards [(positiveBirths_iff M).mp hpos] with ω hp
    unfold H cutLitterCount
    rw [cutPast_eq_bornBy M b ω hp]
    apply tsum_congr
    intro u
    by_cases hu : u ∈ bornBy M b ω <;> simp [birthTest, hu, G]
  have hroot : (∫⁻ ω, G (M.reproduction [] ω) ∂M.law) = M.intensity Set.univ := by
    rw [(hasReproductionIntensity_iff M).mp hint Set.univ MeasurableSet.univ]
    apply lintegral_congr
    intro ω
    rw [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply]
    simp [G]
  have hT (ω : Ω) : (∑' u, birthTest M b (fun _ => 1) u ω) = M.totalBirths b ω := by
    rw [M.totalBirths_eq]
    rfl
  have hfin : (∫⁻ r, cutLitterCount b r ∂(M.law.map (fun ω u => M.reproduction u ω))) ≠ ⊤ := by
    rw [lintegral_map (measurable_cutLitterCount b) hr, lintegral_congr_ae he,
      lintegral_pastTest_mul_litter M hm hi hl b measurable_const hG, hroot]
    simp_rw [hT]
    exact ENNReal.mul_ne_top
      (lintegral_totalBirths_ne_top_of_regular M hint hpos hone χ hχ b) hlitter
  let _ : IsProbabilityMeasure (M.law.map (fun ω u => M.reproduction u ω)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  exact (integrable_const _).add
    (integrable_toReal_of_lintegral_ne_top (measurable_cutLitterCount b).aemeasurable hfin)

/-- At every fixed age up to the horizon the field frontier weight is bounded by the
common envelope almost surely. Regularity, the reproduction intensity, positive birth ages and
Malthusian normalization supply the almost-sure finite-cut hypothesis used by the bound. -/
theorem ae_fieldFrontierWeight_le_frontierEnvelope {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (χ : AddressedReproduction.Characteristic Ω) (hχ : M.RegularCharacteristic χ)
    (hint : M.HasReproductionIntensity) (hpos : M.PositiveBirths) (hone : M.MalthusianOne)
    (b a : ℝ) (ha : a ≤ b) :
    ∀ᵐ r ∂(M.law.map (fun ω u => M.reproduction u ω)),
      fieldFrontierWeight a r ≤ frontierEnvelope b r := by
  obtain ⟨hm, _, _⟩ := reproduction_laws_of_regular M χ hχ
  have hr : Measurable (fun ω u => M.reproduction u ω) := Measurable.of_eval hm
  rw [ae_map_iff hr.aemeasurable]
  · filter_upwards [(positiveBirths_iff M).mp hpos,
      ae_finite_births_of_regular M hint hpos hone χ hχ] with ω hp hf
    let r : ReproductionField := fun u => M.reproduction u ω
    show fieldFrontierWeight a r ≤ frontierEnvelope b r
    by_cases hneg : a < 0
    · simp only [fieldFrontierWeight, hneg, ite_true, frontierEnvelope]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg
    let D := comingGeneration M a ω
    let P := bornBy M b ω
    have hdf := finite_comingGeneration M a ω (hf a)
    have hpf := finite_bornBy M b ω (hf b)
    let _ := hdf.fintype
    let _ := hpf.fintype
    have hle : fieldFrontierWeight a r ≤ (D.ncard : ℝ) := by
      have he : cutFrontier a r = D := cutFrontier_eq_comingGeneration M a ω hp
      simp only [fieldFrontierWeight, hneg, ite_false, he]
      rw [← tsum_subtype D, tsum_fintype]
      calc
        _ ≤ ∑ _ : D, (1 : ℝ) := Finset.sum_le_sum fun u _ => by
          have htime : a < M.birthTime ω u := by obtain ⟨_, _, _, _, _, h⟩ := u.2; exact h
          exact Real.exp_le_one_iff.mpr (by
            rw [← M.birthTime_eq]
            linarith)
        _ = _ := by simp
    have hcount : (D.ncard : ℝ) ≤ ∑' u : P, ((M.reproduction u ω).1 : ℝ) := by
      refine (frontier_count_le_litter_sum M a ω (hf a)).trans ?_
      let f (u : Address) : ℝ := (M.reproduction u ω).1
      change (∑' u : bornBy M a ω, f u) ≤ (∑' u : P, f u)
      rw [tsum_subtype _ f, tsum_subtype _ f]
      have hP₀ := finite_bornBy M a ω (hf a)
      have hsub : bornBy M a ω ⊆ P := fun _ h => ⟨h.1, h.2.trans ha⟩
      have h₁ : Summable ((bornBy M a ω).indicator f) :=
        summable_of_hasFiniteSupport (hP₀.subset (support_indicator_subset ..))
      have h₂ : Summable (P.indicator f) :=
        summable_of_hasFiniteSupport (hpf.subset (support_indicator_subset ..))
      refine h₁.tsum_le_tsum (fun u => ?_) h₂
      by_cases hu : u ∈ bornBy M a ω
      · rw [indicator_of_mem hu, indicator_of_mem (hsub hu)]
      · rw [indicator_of_notMem hu]
        exact indicator_nonneg (fun _ _ => Nat.cast_nonneg _) u
    have he : (∑' u : P, ((M.reproduction u ω).1 : ℝ)) = (cutLitterCount b r).toReal := by
      rw [cutLitterCount, cutPast_eq_bornBy M b ω hp, ← tsum_subtype P, tsum_fintype, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.natCast_ne_top _)]
      simp [r]
    rw [frontierEnvelope, ← he]
    exact (hle.trans hcount).trans (le_add_of_nonneg_left zero_le_one)
  · exact measurableSet_le
      (measurable_fieldFrontierWeight.comp (measurable_const.prodMk measurable_id))
      (measurable_frontierEnvelope b)

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
