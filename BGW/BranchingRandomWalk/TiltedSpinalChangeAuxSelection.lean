/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxBase
import all BGW.BranchingRandomWalk.TiltedSpinalChangeAuxLaw

/-!
# Fixed-address selection for the assembled tilted field

The product of the child weights at the strict ancestors gives the field density on the event
that the marked ray passes through a given address. Coordinates outside the subtree of that
address keep their original independent law.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite

private local instance tscSelectionAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance tscSelectionAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

variable {R : Measure Reproduction} [IsProbabilityMeasure R] {ρ : ℝ}

private def tscAncestor (u : Address) (k : Fin u.length) : Address := u.take k

private theorem tscAncestor_length (u : Address) (k : Fin u.length) :
    (tscAncestor u k).length = k :=
  List.length_take_of_le k.isLt.le

private theorem tscAncestor_injective (u : Address) : Function.Injective (tscAncestor u) := by
  intro i j hij
  apply Fin.ext
  simpa only [tscAncestor_length] using congrArg List.length hij

private theorem tsc_spineAddress_eq_iff (spine : ℕ → ℕ) (u : Address) :
    criticalSpineAddress spine u.length = u ↔ ∀ k : Fin u.length, spine k = u[k.val] := by
  induction u generalizing spine with
  | nil => simp [criticalSpineAddress]
  | cons j u ih =>
    simp only [List.length_cons, tscSpineAddress_cons, List.cons.injEq, Fin.forall_fin_succ]
    exact and_congr_right fun _ => ih (fun k => spine (k + 1))

private theorem tsc_vertexWeight_prod (ρ x : ℝ) (ω : ReproductionField) (u : Address) :
    tscVertexWeight ρ x u.length ω u =
      ∏ k : Fin u.length, tscMarkedStepWeight ρ (ω (tscAncestor u k), u[k.val]) := by
  induction u generalizing x ω with
  | nil => simp [tscVertexWeight]
  | cons j u ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    change _ = tscMarkedStepWeight ρ (ω [], j) *
      ∏ k : Fin u.length, tscMarkedStepWeight ρ
        (subfield ω j (tscAncestor u k), u[k.val])
    rw [← ih (x + (ω []).2 (j - 1)) (subfield ω j)]
    by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
    · have hp : Present (tree ω) (j :: u) ↔ Present (tree (subfield ω j)) u := by
        rw [present_cons, degree_tree, child_tree_eq _ hj]
        simp [hj]
      by_cases hu : Present (tree (subfield ω j)) u
      · simp only [tscVertexWeight, hp, hu, and_self,
          List.length_cons, ↓reduceIte,
          tscMarkedStepWeight, tscValidMarkedStep, hj, position_cons,
          ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      · simp [tscVertexWeight, hp, hu]
    · have hnot : ¬ Present (tree ω) (j :: u) := by
        rw [present_cons, degree_tree]
        exact fun h => hj ⟨h.1, h.2.1⟩
      simp [tscVertexWeight, tscMarkedStepWeight, tscValidMarkedStep, hnot, hj]

private theorem tscMarkedStepLaw_litter_slice (j : ℕ) {B : Set Reproduction}
    (hB : MeasurableSet B) :
    tscMarkedStepLaw R ρ (B ×ˢ {j}) = ∫⁻ r in B, tscMarkedStepWeight ρ (r, j) ∂R := by
  rw [tscMarkedStepLaw, withDensity_apply _ (hB.prod (measurableSet_singleton j)),
    ← Measure.prod_restrict, lintegral_prod _ (measurable_tscMarkedStepWeight ρ).aemeasurable]
  simp

private theorem tsc_spinalField_ancestor (seq : ℕ → TscMarkedStep)
    (ω : ReproductionField) {u : Address}
    (hu : criticalSpineAddress (fun j => (seq j).2) u.length = u) (k : Fin u.length) :
    tscSpinalField seq ω (tscAncestor u k) = (seq k).1 := by
  have hk := take_criticalSpineAddress (fun j => (seq j).2) k.isLt.le
  rw [hu] at hk
  unfold tscSpinalField
  rw [tscAncestor_length]
  exact ite_eq_left hk

private theorem tsc_spinalField_off_ancestors (seq : ℕ → TscMarkedStep)
    (ω : ReproductionField) {u v : Address}
    (hu : criticalSpineAddress (fun j => (seq j).2) u.length = u)
    (hv : ¬ u <+: v) (ha : ∀ k : Fin u.length, tscAncestor u k ≠ v) :
    tscSpinalField seq ω v = ω v := by
  apply ite_eq_right
  intro h
  by_cases hlt : v.length < u.length
  · let k : Fin u.length := ⟨v.length, hlt⟩
    have hk := take_criticalSpineAddress (fun j => (seq j).2) hlt.le
    rw [hu, ← h] at hk
    exact ha k hk
  · have hk := take_criticalSpineAddress (fun j => (seq j).2) (le_of_not_gt hlt)
    rw [← h, hu] at hk
    exact hv ((List.prefix_iff_eq_take).mpr hk.symm)

private theorem tsc_fieldLaw_lintegral_prod (s : Finset Address)
    (F : Address → Reproduction → ℝ≥0∞) (hF : ∀ v, Measurable (F v)) :
    (∫⁻ ω, ∏ v ∈ s, F v (ω v) ∂fieldLaw R) = ∏ v ∈ s, ∫⁻ r, F v r ∂R := by
  unfold fieldLaw
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun v (ω : ReproductionField) => F v (ω v)) (iIndepFun_infinitePi hF)
    (fun v => (hF v).comp (measurable_pi_apply v))).trans ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← lintegral_map (hF v) (measurable_pi_apply v), Measure.infinitePi_map_eval]

private theorem tsc_tiltedLaw_cylinder (hI : exponentialIntensity R ρ = 1) (x : ℝ)
    (u : Address) (s : Finset Address)
    (t : Address → Set Reproduction) (ht : ∀ v, MeasurableSet (t v))
    (hs : ∀ v ∈ s, ¬ u <+: v) :
    tscTiltedLaw R ρ hI
        {m | m.1 ∈ (s : Set Address).pi t ∧ criticalSpineAddress m.2 u.length = u} =
      ∫⁻ ω in (s : Set Address).pi t, tscVertexWeight ρ x u.length ω u ∂fieldLaw R := by
  let e : Fin u.length ↪ Address := ⟨tscAncestor u, tscAncestor_injective u⟩
  let anc := Finset.univ.map e
  let other := s \ anc
  let T : Address → Set Reproduction := s.piecewise t (fun _ => Set.univ)
  have hT (v : Address) : MeasurableSet (T v) := by
    by_cases hv : v ∈ s <;> simp [T, hv, ht]
  have hmem (k : Fin u.length) : e k ∈ anc := Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hdisj : Disjoint anc other := Finset.disjoint_sdiff
  let M : ℕ → Set TscMarkedStep := fun k =>
    if hk : k < u.length then T (e ⟨k, hk⟩) ×ˢ {u[k]} else Set.univ
  have hM (k : ℕ) : MeasurableSet (M k) := by
    by_cases hk : k < u.length
    · simpa only [M, dite_eq_left hk] using (hT (e ⟨k, hk⟩)).prod
        (measurableSet_singleton u[k])
    · simp [M, hk]
  have hE (seq : ℕ → TscMarkedStep) (ω : ReproductionField)
      (hu : criticalSpineAddress (fun j => (seq j).2) u.length = u) :
      tscSpinalField seq ω ∈ (s : Set Address).pi t ↔
        (∀ k : Fin u.length, (seq k).1 ∈ T (e k)) ∧
          ω ∈ (other : Set Address).pi t := by
    constructor
    · intro h
      refine ⟨fun k => ?_, fun v hv => ?_⟩
      · by_cases hk : e k ∈ s
        · have hh := h (e k) hk
          rw [show tscSpinalField seq ω (e k) = (seq k).1 from
            tsc_spinalField_ancestor seq ω hu k] at hh
          simpa [T, hk] using hh
        · simp [T, hk]
      · obtain ⟨hvs, hva⟩ := Finset.mem_sdiff.mp hv
        have hh := h v hvs
        rwa [tsc_spinalField_off_ancestors seq ω hu (hs v hvs)
          (fun k hkv => hva (hkv ▸ hmem k))] at hh
    · rintro ⟨ha, ho⟩ v hv
      by_cases hva : v ∈ anc
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hva
        rw [show tscSpinalField seq ω (e k) = (seq k).1 from
          tsc_spinalField_ancestor seq ω hu k]
        simpa [T, (show e k ∈ s from hv)] using ha k
      · rw [tsc_spinalField_off_ancestors seq ω hu (hs v hv)
          (fun k hkv => hva (hkv ▸ hmem k))]
        exact ho v (Finset.mem_sdiff.mpr ⟨hv, hva⟩)
  let steps := (Finset.univ : Finset (Fin u.length)).map Fin.valEmbedding
  have hsteps (k : ℕ) : k ∈ steps ↔ k < u.length := by
    simp only [steps, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩
  have hpre : tscAssemble ⁻¹'
      {m | m.1 ∈ (s : Set Address).pi t ∧ criticalSpineAddress m.2 u.length = u} =
      (steps : Set ℕ).pi M ×ˢ (other : Set Address).pi t := by
    ext ⟨seq, ω⟩
    change (tscSpinalField seq ω ∈ (s : Set Address).pi t ∧
      criticalSpineAddress (fun j => (seq j).2) u.length = u) ↔ _
    have hMiff : seq ∈ (steps : Set ℕ).pi M ↔
        ∀ k : Fin u.length, (seq k).1 ∈ T (e k) ∧ (seq k).2 = u[k.val] := by
      constructor
      · intro h k
        simpa [M, k.isLt] using h k (hsteps _ |>.mpr k.isLt)
      · intro h k hk
        have hk' := (hsteps k).mp hk
        simpa [M, hk'] using h ⟨k, hk'⟩
    constructor
    · rintro ⟨h, hu⟩
      obtain ⟨ha, ho⟩ := (hE seq ω hu).mp h
      exact ⟨hMiff.mpr fun k => ⟨ha k, (tsc_spineAddress_eq_iff _ _).mp hu k⟩, ho⟩
    · rintro ⟨hm, ho⟩
      have hh := hMiff.mp hm
      have hu := (tsc_spineAddress_eq_iff (fun j => (seq j).2) u).mpr
        fun k => (hh k).2
      exact ⟨(hE seq ω hu).mpr ⟨fun k => (hh k).1, ho⟩, hu⟩
  let _ : IsProbabilityMeasure (tscMarkedStepLaw R ρ) := tscMarkedStepLaw_probability hI
  have hleft : tscTiltedLaw R ρ hI
      {m | m.1 ∈ (s : Set Address).pi t ∧ criticalSpineAddress m.2 u.length = u} =
      (∏ k : Fin u.length, ∫⁻ r in T (e k), tscMarkedStepWeight ρ (r, u[k.val]) ∂R) *
        ∏ v ∈ other, R (t v) := by
    rw [tscTiltedLaw, Measure.map_apply measurable_tscAssemble,
      hpre, Measure.prod_prod, fieldLaw, Measure.infinitePi_pi _ (fun k _ => hM k),
      Measure.infinitePi_pi _ (fun v _ => ht v), Finset.prod_map]
    · congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Fin.valEmbedding_apply, M, k.isLt, dite_eq_left]
      exact tscMarkedStepLaw_litter_slice u[k.val] (hT (e k))
    · exact ((MeasurableSet.pi s.countable_toSet fun v _ => ht v).preimage
        measurable_fst).inter (measurableSet_eq_fun
          ((measurable_tscSpineAddress u.length).comp measurable_snd) measurable_const)
  let F (v : Address) : Reproduction → ℝ≥0∞ := (T v).indicator fun r =>
    if v ∈ anc then tscMarkedStepWeight ρ (r, u[v.length]!) else 1
  have hF (v : Address) : Measurable (F v) := by
    apply Measurable.indicator _ (hT v)
    by_cases h : v ∈ anc
    · simp only [ite_eq_left h]
      exact (measurable_tscMarkedStepWeight ρ).comp
        (measurable_id.prodMk (measurable_const (a := u[v.length]!)))
    · simp [h, measurable_const]
  have hFa (k : Fin u.length) (r : Reproduction) :
      F (e k) r = (T (e k)).indicator (fun r => tscMarkedStepWeight ρ (r, u[k.val])) r := by
    have hlen : (e k).length = k := tscAncestor_length u k
    simp [F, hmem k, hlen, k.isLt]
  have hFo (v : Address) (hv : v ∈ other) (r : Reproduction) :
      F v r = (t v).indicator 1 r := by
    obtain ⟨hv, hna⟩ := Finset.mem_sdiff.mp hv
    simp [F, T, hv, hna, Pi.one_def]
  have hprod (ω : ReproductionField) :
      ((s : Set Address).pi t).indicator
          (fun ω => tscVertexWeight ρ x u.length ω u) ω =
        ∏ v ∈ anc ∪ other, F v (ω v) := by
    rw [Finset.prod_union hdisj, Finset.prod_map]
    have hrest := Finset.prod_congr (M := ℝ≥0∞) rfl
      (fun v hv => hFo v hv (ω v))
    rw [hrest, ← Set.indicator_pi_one_apply]
    simp only [hFa, Set.indicator, Finset.prod_ite_zero]
    have hconditions : ω ∈ (s : Set Address).pi t ↔
        (∀ k : Fin u.length, ω (e k) ∈ T (e k)) ∧ ∀ v ∈ other, ω v ∈ t v := by
      constructor
      · intro hh
        refine ⟨fun k => ?_, fun v hv => hh v (Finset.mem_sdiff.mp hv).1⟩
        by_cases hk : e k ∈ s
        · simpa [T, hk] using hh (e k) hk
        · simp [T, hk]
      · rintro ⟨ha, ho⟩ v hv
        by_cases hva : v ∈ anc
        · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hva
          simpa [T, (show e k ∈ s from hv)] using ha k
        · exact ho v (Finset.mem_sdiff.mpr ⟨hv, hva⟩)
    simp only [hconditions, Finset.mem_univ, true_implies]
    have hw : tscVertexWeight ρ x u.length ω u =
        ∏ k : Fin u.length, tscMarkedStepWeight ρ (ω (e k), u[k.val]) :=
      tsc_vertexWeight_prod ρ x ω u
    rw [hw]
    have ho : ω ∈ (other : Set Address).pi t ↔ ∀ v ∈ other, ω v ∈ t v := Iff.rfl
    by_cases hp : ∀ k : Fin u.length, ω (e k) ∈ T (e k)
    · by_cases hq : ω ∈ (other : Set Address).pi t
      · rw [ite_eq_left ⟨hp, ho.mp hq⟩, ite_eq_left hp, ite_eq_left hq]
        exact (mul_one _).symm
      · have hn : ¬ ((∀ k : Fin u.length, ω (e k) ∈ T (e k)) ∧
            ∀ v ∈ other, ω v ∈ t v) := fun h => hq (ho.mpr h.2)
        rw [ite_eq_right hn, ite_eq_right hq, mul_zero]
    · have hn : ¬ ((∀ k : Fin u.length, ω (e k) ∈ T (e k)) ∧
          ∀ v ∈ other, ω v ∈ t v) := fun h => hp h.1
      rw [ite_eq_right hn, ite_eq_right hp, zero_mul]
  rw [hleft, ← lintegral_indicator (MeasurableSet.pi s.countable_toSet fun v _ => ht v)]
  simp_rw [hprod]
  rw [tsc_fieldLaw_lintegral_prod _ _ hF, Finset.prod_union hdisj, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp_rw [hFa, lintegral_indicator (hT (e k))]
  · refine Finset.prod_congr rfl fun v hv => ?_
    simp_rw [hFo v hv, lintegral_indicator_one (ht v)]

private abbrev TscOutside (u : Address) := {v : Address // ¬ u <+: v}

private def tscOutsideField (u : Address) (ω : ReproductionField) :
    TscOutside u → Reproduction :=
  fun v => ω v.val

private theorem measurable_tscOutsideField (u : Address) : Measurable (tscOutsideField u) :=
  Measurable.of_eval fun v => measurable_pi_apply v.val

private theorem tsc_tiltedLaw_selection_outside (hI : exponentialIntensity R ρ = 1) (x : ℝ)
    (u : Address) (A : Set (TscOutside u → Reproduction)) (hA : MeasurableSet A) :
    tscTiltedLaw R ρ hI
        {m | tscOutsideField u m.1 ∈ A ∧ criticalSpineAddress m.2 u.length = u} =
      ∫⁻ ω in tscOutsideField u ⁻¹' A, tscVertexWeight ρ x u.length ω u ∂fieldLaw R := by
  let _ : IsProbabilityMeasure (tscTiltedLaw R ρ hI) := tscTiltedLaw_probability hI
  let P := tscTiltedLaw R ρ hI
  let W : ReproductionField → ℝ≥0∞ := fun ω => tscVertexWeight ρ x u.length ω u
  let E : Set CriticalMarkedField := {m | criticalSpineAddress m.2 u.length = u}
  let g : CriticalMarkedField → TscOutside u → Reproduction := tscOutsideField u ∘ Prod.fst
  have hg : Measurable g := (measurable_tscOutsideField u).comp measurable_fst
  have hset (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
      ((P.restrict E).map g) B =
        P {m | tscOutsideField u m.1 ∈ B ∧ criticalSpineAddress m.2 u.length = u} := by
    rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB)]
    rfl
  have hR (B : Set (TscOutside u → Reproduction)) (hB : MeasurableSet B) :
      (((fieldLaw R).withDensity W).map (tscOutsideField u)) B =
        ∫⁻ ω in tscOutsideField u ⁻¹' B, W ω ∂fieldLaw R := by
    rw [Measure.map_apply (measurable_tscOutsideField u) hB, withDensity_apply _
      (measurable_tscOutsideField u hB)]
  let C := squareCylinders (fun _ : TscOutside u => {B : Set Reproduction | MeasurableSet B})
  have hC (B : Set (TscOutside u → Reproduction)) (hB : B ∈ C) :
      ((P.restrict E).map g) B =
        (((fieldLaw R).withDensity W).map (tscOutsideField u)) B := by
    obtain ⟨s, t, ht, rfl⟩ := hB
    have ht' (i : TscOutside u) : MeasurableSet (t i) := ht i (Set.mem_univ _)
    let e : TscOutside u ↪ Address := ⟨Subtype.val, Subtype.val_injective⟩
    let T (v : Address) : Set Reproduction := if hv : ¬ u <+: v then t ⟨v, hv⟩ else Set.univ
    have hT (v : Address) : MeasurableSet (T v) := by
      by_cases hv : ¬ u <+: v
      · simpa only [T, dite_eq_left hv] using ht' ⟨v, hv⟩
      · simpa only [T, dite_eq_right hv] using MeasurableSet.univ
    have hpre : tscOutsideField u ⁻¹' (s : Set (TscOutside u)).pi t =
        (s.map e : Set Address).pi T := by
      ext ω
      constructor
      · intro h v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
        simpa [T, e, i.property, tscOutsideField] using h i hi
      · intro h i hi
        have hv := h (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        simpa [T, e, i.property, tscOutsideField] using hv
    have hm := MeasurableSet.pi s.countable_toSet (fun i _ => ht' i)
    rw [hset _ hm, hR _ hm, hpre]
    change P {m | m.1 ∈ tscOutsideField u ⁻¹' (s : Set (TscOutside u)).pi t ∧ _} = _
    rw [hpre]
    apply tsc_tiltedLaw_cylinder hI x u _ T hT
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact i.property
  have htotal : (Set.univ : Set (TscOutside u → Reproduction)) ∈ C :=
    ⟨∅, fun _ => Set.univ, by simp, by simp⟩
  have heq := ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (by simp))
    hC (hC _ htotal)
  rw [← hset _ hA, ← hR _ hA, heq]

private theorem tsc_present_congr_depth {ω η : ReproductionField} (u : Address)
    (heq : ∀ v : Address, v.length < u.length → ω v = η v) :
    Present (tree ω) u ↔ Present (tree η) u := by
  induction u generalizing ω η with
  | nil => simp
  | cons j u ih =>
    have hr : ω [] = η [] := heq [] (by simp)
    simp only [present_cons, degree_tree, hr]
    by_cases hj : 1 ≤ j ∧ j ≤ (η []).1
    · have hj' : 1 ≤ j ∧ j ≤ (ω []).1 := hr ▸ hj
      rw [child_tree_eq _ hj, child_tree_eq _ hj']
      simp only [hj.1, hj.2, true_and]
      exact ih (fun v hv => heq (j :: v) (by simpa only [List.length_cons,
        Nat.add_lt_add_iff_right] using hv))
    · tauto

private def tscExtendOutside (u : Address) (f : TscOutside u → Reproduction) :
    ReproductionField :=
  fun v => if h : ¬ u <+: v then f ⟨v, h⟩ else (0, fun _ => 0)

private theorem measurable_tscExtendOutside (u : Address) :
    Measurable (tscExtendOutside u) := by
  apply Measurable.of_eval
  intro v
  by_cases h : ¬ u <+: v
  · simpa [tscExtendOutside, h] using
      (measurable_pi_apply (⟨v, h⟩ : TscOutside u) :
        Measurable (fun f : TscOutside u → Reproduction => f ⟨v, h⟩))
  · simp [tscExtendOutside, h, measurable_const]

private theorem tsc_generationRestriction_extendOutside (u : Address) (ω : ReproductionField) :
    criticalGenerationRestriction u.length (tscExtendOutside u (tscOutsideField u ω)) =
      criticalGenerationRestriction u.length ω := by
  let η := tscExtendOutside u (tscOutsideField u ω)
  have heq (v : Address) (hv : v.length < u.length) : η v = ω v := by
    have hp : ¬ u <+: v := fun h => (not_le_of_gt hv) h.length_le
    simp [η, tscExtendOutside, tscOutsideField, hp]
  change criticalGenerationRestriction u.length η = _
  funext v
  by_cases hv : v.length < u.length
  · have hp := tsc_present_congr_depth (ω := η) (η := ω) v
      (fun w hw => heq w (hw.trans hv))
    simp [criticalGenerationRestriction, hv, hp, heq v hv]
  · simp [criticalGenerationRestriction, hv]

private theorem tsc_tiltedLaw_generation_selection (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (n : ℕ) (u : Address) (A : Set ReproductionField)
    (hA : MeasurableSet[criticalGenerationMeasurableSpace n] A) :
    tscTiltedLaw R ρ hI {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, tscVertexWeight ρ x n ω u ∂fieldLaw R := by
  by_cases hu : u.length = n
  · subst n
    obtain ⟨B, hB, rfl⟩ := hA
    let g := criticalGenerationRestriction u.length ∘ tscExtendOutside u
    have hg : Measurable g := (measurable_tscGenerationRestriction u.length).comp
      (measurable_tscExtendOutside u)
    have hpre : tscOutsideField u ⁻¹' (g ⁻¹' B) =
        criticalGenerationRestriction u.length ⁻¹' B := by
      ext ω
      change criticalGenerationRestriction u.length
        (tscExtendOutside u (tscOutsideField u ω)) ∈ B ↔ _
      rw [tsc_generationRestriction_extendOutside]
      rfl
    convert tsc_tiltedLaw_selection_outside hI x u (g ⁻¹' B) (hg hB) using 2
    · ext m
      change (_ ∧ _) ↔ (m.1 ∈ tscOutsideField u ⁻¹' (g ⁻¹' B) ∧ _)
      rw [hpre]
    · rw [hpre]
  · have hset : {m : CriticalMarkedField |
        m.1 ∈ A ∧ criticalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ length_criticalSpineAddress m.2 n)
    simp [hset, tscVertexWeight, hu]

private theorem tsc_tiltedLaw_generation_density (hI : exponentialIntensity R ρ = 1)
    (x : ℝ) (n : ℕ) :
    ((tscTiltedLaw R ρ hI).map Prod.fst).trim (criticalGenerationMeasurableSpace_le n) =
      ((fieldLaw R).trim (criticalGenerationMeasurableSpace_le n)).withDensity
        (tscGenerationDensity ρ x n) := by
  have hle := criticalGenerationMeasurableSpace_le n
  refine @Measure.ext ReproductionField (criticalGenerationMeasurableSpace n) _ _
    (fun A hA => ?_)
  have hA' := hle A hA
  let E (u : Address) : Set CriticalMarkedField :=
    {m | m.1 ∈ A ∧ criticalSpineAddress m.2 n = u}
  have hE (u : Address) : MeasurableSet (E u) :=
    (measurable_fst hA').inter (measurableSet_eq_fun
      ((measurable_tscSpineAddress n).comp measurable_snd) measurable_const)
  have hdis : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun m hi hj => hij ?_
    exact hi.2.symm.trans hj.2
  have hcover : Prod.fst ⁻¹' A = ⋃ u, E u := by
    ext m
    simp [E]
  have hW (u : Address) : Measurable (fun ω => tscVertexWeight ρ x n ω u) := by
    unfold tscVertexWeight
    apply Measurable.ite
    · by_cases hu : u.length = n
      · simpa [hu] using (measurableSet_present u).preimage measurable_tree
      · simp [hu]
    · exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (measurable_const.mul ((measurable_position x u).sub_const x)))
    · exact measurable_const
  rw [trim_measurableSet_eq hle hA, Measure.map_apply measurable_fst hA',
    hcover, measure_iUnion hdis hE, withDensity_apply _ hA,
    setLIntegral_trim hle (tscProof_measurable_generationDensity ρ x n) hA]
  unfold tscGenerationDensity
  rw [lintegral_tsum (fun u => (hW u).aemeasurable)]
  exact tsum_congr fun u => tsc_tiltedLaw_generation_selection hI x n u A hA

end BGW.BranchingRandomWalk
