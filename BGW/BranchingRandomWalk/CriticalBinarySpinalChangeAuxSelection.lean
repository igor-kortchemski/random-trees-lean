/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi
import all BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxCore
import BGW.BranchingRandomWalk.CriticalBinarySpinalChangeAuxProofs

/-!
# Fixed-address selection for the tilted marked field

The product of the child weights at the strict ancestors gives the field density
on the event that the marked ray passes through a given address.
-/

noncomputable section

open MeasureTheory ProbabilityTheory MeasurableSpace
open scoped BigOperators ENNReal Classical

namespace BGW.BranchingRandomWalk

open BGW BGW.LocallyFinite

private local instance binarySpinalSelectionAddressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance binarySpinalSelectionAddressMeasurableSingletonClass :
    MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private def binarySpinalAncestor (u : Address) (k : Fin u.length) : Address := u.take k

private theorem binarySpinalAncestor_length (u : Address) (k : Fin u.length) :
    (binarySpinalAncestor u k).length = k :=
  List.length_take_of_le k.isLt.le

private theorem binarySpinalAncestor_injective (u : Address) : Function.Injective (binarySpinalAncestor u) := by
  intro i j hij
  apply Fin.ext
  simpa only [binarySpinalAncestor_length] using congrArg List.length hij

private theorem binarySpinal_take_spineAddress (spine : ℕ → ℕ) {k n : ℕ} (hkn : k ≤ n) :
    (binarySpinalSpineAddress spine n).take k = binarySpinalSpineAddress spine k := by
  induction n with
  | zero => rw [Nat.eq_zero_of_le_zero hkn]; rfl
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact List.take_of_length_le (binarySpinal_length_spineAddress spine _).le
    · have hle := Nat.le_of_lt_succ hlt
      rw [binarySpinalSpineAddress, List.take_append_of_le_length
        (by simpa only [binarySpinal_length_spineAddress] using hle)]
      exact ih hle

private theorem binarySpinal_spineAddress_eq_of_recursion (a : (ℕ → ℕ) → ℕ → Address)
    (hzero : ∀ s, a s 0 = []) (hsucc : ∀ s n, a s (n + 1) = a s n ++ [s n])
    (s : ℕ → ℕ) (n : ℕ) :
    a s n = binarySpinalSpineAddress s n := by
  induction n with
  | zero => exact hzero s
  | succ n ih => rw [hsucc, binarySpinalSpineAddress, ih]

private theorem binarySpinalSpineAddress_eq_criticalSpineAddress (spine : ℕ → ℕ) (n : ℕ) :
    binarySpinalSpineAddress spine n = binarySpinal_criticalSpineAddress spine n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [binarySpinalSpineAddress, binarySpinal_criticalSpineAddress, ih]

private theorem binarySpinal_addr_eq_criticalSpineAddress (a : (ℕ → ℕ) → ℕ → Address)
    (hzero : ∀ s, a s 0 = []) (hsucc : ∀ s n, a s (n + 1) = a s n ++ [s n])
    (s : ℕ → ℕ) (n : ℕ) :
    a s n = binarySpinal_criticalSpineAddress s n :=
  (binarySpinal_spineAddress_eq_of_recursion a hzero hsucc s n).trans (binarySpinalSpineAddress_eq_criticalSpineAddress s n)

private theorem binarySpinal_spineAddress_eq_iff (spine : ℕ → ℕ) (u : Address) :
    binarySpinalSpineAddress spine u.length = u ↔ ∀ k : Fin u.length, spine k = u[k.val] := by
  induction u generalizing spine with
  | nil => simp [binarySpinalSpineAddress]
  | cons j u ih =>
    simp only [List.length_cons, binarySpinalSpineAddress_cons, List.cons.injEq, Fin.forall_fin_succ]
    exact and_congr_right fun _ => ih (fun k => spine (k + 1))

private theorem binarySpinal_tiltedVertexWeight_prod (x : ℝ) (ω : ReproductionField) (u : Address) :
    binarySpinal_criticalTiltedVertexWeight x u.length ω u =
      ∏ k : Fin u.length, binarySpinalMarkedStepWeight (ω (binarySpinalAncestor u k), u[k.val]) := by
  induction u generalizing x ω with
  | nil => simp [binarySpinal_criticalTiltedVertexWeight]
  | cons j u ih =>
    simp only [List.length_cons, Fin.prod_univ_succ]
    change _ = binarySpinalMarkedStepWeight (ω [], j) *
      ∏ k : Fin u.length, binarySpinalMarkedStepWeight
        (subfield ω j (binarySpinalAncestor u k), u[k.val])
    rw [← ih (x + (ω []).2 (j - 1)) (subfield ω j)]
    by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
    · have hp : Present (tree ω) (j :: u) ↔ Present (tree (subfield ω j)) u := by
        rw [present_cons, degree_tree, child_tree_eq _ hj]
        simp [hj]
      by_cases hu : Present (tree (subfield ω j)) u
      · simp only [binarySpinal_criticalTiltedVertexWeight, hp, hu, and_self,
          List.length_cons, eq_self, ↓reduceIte,
          binarySpinalMarkedStepWeight, binarySpinalValidMarkedStep, hj, position_cons,
          binarySpinal_criticalBinaryTilt, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      · simp [binarySpinal_criticalTiltedVertexWeight, hp, hu]
    · have hnot : ¬ Present (tree ω) (j :: u) := by
        rw [present_cons, degree_tree]
        exact fun h => hj ⟨h.1, h.2.1⟩
      simp [binarySpinal_criticalTiltedVertexWeight, binarySpinalMarkedStepWeight,
        binarySpinalValidMarkedStep, hnot, hj]

private theorem binarySpinalMarkedStepLaw_litter_slice (j : ℕ) {B : Set Reproduction}
    (hB : MeasurableSet B) :
    binarySpinalMarkedStepLaw (B ×ˢ {j}) =
      ∫⁻ r in B, binarySpinalMarkedStepWeight (r, j) ∂sharedShiftCriticalBinaryLaw := by
  rw [binarySpinalMarkedStepLaw, withDensity_apply _ (hB.prod (measurableSet_singleton j)),
    ← Measure.prod_restrict, lintegral_prod _ measurable_binarySpinalMarkedStepWeight.aemeasurable]
  simp

private theorem binarySpinal_spinalField_ancestor (seq : ℕ → BinarySpinalMarkedStep)
    (ω : ReproductionField) {u : Address}
    (hu : binarySpinalSpineAddress (fun j => (seq j).2) u.length = u) (k : Fin u.length) :
    binarySpinalField seq ω (binarySpinalAncestor u k) = (seq k).1 := by
  have hk := binarySpinal_take_spineAddress (fun j => (seq j).2) k.isLt.le
  rw [hu] at hk
  unfold binarySpinalField
  rw [binarySpinalAncestor_length]
  exact ite_eq_left hk

private theorem binarySpinal_spinalField_off_ancestors (seq : ℕ → BinarySpinalMarkedStep)
    (ω : ReproductionField) {u v : Address}
    (hu : binarySpinalSpineAddress (fun j => (seq j).2) u.length = u)
    (hv : ¬ u <+: v) (ha : ∀ k : Fin u.length, binarySpinalAncestor u k ≠ v) :
    binarySpinalField seq ω v = ω v := by
  apply ite_eq_right
  intro h
  by_cases hlt : v.length < u.length
  · let k : Fin u.length := ⟨v.length, hlt⟩
    have hk := binarySpinal_take_spineAddress (fun j => (seq j).2) hlt.le
    rw [hu, ← h] at hk
    exact ha k hk
  · have hk := binarySpinal_take_spineAddress (fun j => (seq j).2) (le_of_not_gt hlt)
    rw [← h, hu] at hk
    exact hv ((List.prefix_iff_eq_take).mpr hk.symm)

private theorem binarySpinal_fieldLaw_lintegral_prod (s : Finset Address)
    (F : Address → Reproduction → ℝ≥0∞) (hF : ∀ v, Measurable (F v)) :
    (∫⁻ ω, ∏ v ∈ s, F v (ω v) ∂fieldLaw sharedShiftCriticalBinaryLaw) =
      ∏ v ∈ s, ∫⁻ r, F v r ∂sharedShiftCriticalBinaryLaw := by
  unfold fieldLaw
  refine (lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun v (ω : ReproductionField) => F v (ω v)) (iIndepFun_infinitePi hF)
    (fun v => (hF v).comp (measurable_pi_apply v))).trans ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← lintegral_map (hF v) (measurable_pi_apply v), Measure.infinitePi_map_eval]

private theorem binarySpinal_tiltedLaw_cylinder (x : ℝ) (u : Address) (s : Finset Address)
    (t : Address → Set Reproduction) (ht : ∀ v, MeasurableSet (t v))
    (hs : ∀ v ∈ s, ¬ u <+: v) :
    binarySpinalTiltedMarkedFieldLaw
        {m | m.1 ∈ (s : Set Address).pi t ∧ binarySpinalSpineAddress m.2 u.length = u} =
      ∫⁻ ω in (s : Set Address).pi t,
        binarySpinal_criticalTiltedVertexWeight x u.length ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let e : Fin u.length ↪ Address := ⟨binarySpinalAncestor u, binarySpinalAncestor_injective u⟩
  let anc := Finset.univ.map e
  let other := s \ anc
  let T : Address → Set Reproduction := s.piecewise t (fun _ => Set.univ)
  have hT (v : Address) : MeasurableSet (T v) := by
    by_cases hv : v ∈ s <;> simp [T, hv, ht]
  have hmem (k : Fin u.length) : e k ∈ anc := Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hdisj : Disjoint anc other := Finset.disjoint_sdiff
  let M : ℕ → Set BinarySpinalMarkedStep := fun k =>
    if hk : k < u.length then T (e ⟨k, hk⟩) ×ˢ {u[k]} else Set.univ
  have hM (k : ℕ) : MeasurableSet (M k) := by
    by_cases hk : k < u.length
    · simpa only [M, dite_eq_left hk] using (hT (e ⟨k, hk⟩)).prod
        (measurableSet_singleton u[k])
    · simp [M, hk]
  have hE (seq : ℕ → BinarySpinalMarkedStep) (ω : ReproductionField)
      (hu : binarySpinalSpineAddress (fun j => (seq j).2) u.length = u) :
      binarySpinalField seq ω ∈ (s : Set Address).pi t ↔
        (∀ k : Fin u.length, (seq k).1 ∈ T (e k)) ∧
          ω ∈ (other : Set Address).pi t := by
    constructor
    · intro h
      refine ⟨fun k => ?_, fun v hv => ?_⟩
      · by_cases hk : e k ∈ s
        · have hh := h (e k) hk
          rw [show binarySpinalField seq ω (e k) = (seq k).1 from
            binarySpinal_spinalField_ancestor seq ω hu k] at hh
          simpa [T, hk] using hh
        · simp [T, hk]
      · obtain ⟨hvs, hva⟩ := Finset.mem_sdiff.mp hv
        have hh := h v hvs
        rwa [binarySpinal_spinalField_off_ancestors seq ω hu (hs v hvs)
          (fun k hkv => hva (hkv ▸ hmem k))] at hh
    · rintro ⟨ha, ho⟩ v hv
      by_cases hva : v ∈ anc
      · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hva
        rw [show binarySpinalField seq ω (e k) = (seq k).1 from
          binarySpinal_spinalField_ancestor seq ω hu k]
        simpa [T, (show e k ∈ s from hv)] using ha k
      · rw [binarySpinal_spinalField_off_ancestors seq ω hu (hs v hv)
          (fun k hkv => hva (hkv ▸ hmem k))]
        exact ho v (Finset.mem_sdiff.mpr ⟨hv, hva⟩)
  let steps := (Finset.univ : Finset (Fin u.length)).map Fin.valEmbedding
  have hsteps (k : ℕ) : k ∈ steps ↔ k < u.length := by
    simp only [steps, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ i.isLt, fun hk => ⟨⟨k, hk⟩, rfl⟩⟩
  have hpre : binarySpinalAssemble ⁻¹'
      {m | m.1 ∈ (s : Set Address).pi t ∧ binarySpinalSpineAddress m.2 u.length = u} =
      (steps : Set ℕ).pi M ×ˢ (other : Set Address).pi t := by
    ext ⟨seq, ω⟩
    change (binarySpinalField seq ω ∈ (s : Set Address).pi t ∧
      binarySpinalSpineAddress (fun j => (seq j).2) u.length = u) ↔ _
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
      exact ⟨hMiff.mpr fun k => ⟨ha k, (binarySpinal_spineAddress_eq_iff _ _).mp hu k⟩, ho⟩
    · rintro ⟨hm, ho⟩
      have hh := hMiff.mp hm
      have hu := (binarySpinal_spineAddress_eq_iff (fun j => (seq j).2) u).mpr
        fun k => (hh k).2
      exact ⟨(hE seq ω hu).mpr ⟨fun k => (hh k).1, ho⟩, hu⟩
  let _ : IsProbabilityMeasure binarySpinalMarkedStepLaw := binarySpinalMarkedStepLaw_probability
  have hleft : binarySpinalTiltedMarkedFieldLaw
      {m | m.1 ∈ (s : Set Address).pi t ∧ binarySpinalSpineAddress m.2 u.length = u} =
      (∏ k : Fin u.length, ∫⁻ r in T (e k),
        binarySpinalMarkedStepWeight (r, u[k.val]) ∂sharedShiftCriticalBinaryLaw) *
        ∏ v ∈ other, sharedShiftCriticalBinaryLaw (t v) := by
    rw [binarySpinalTiltedMarkedFieldLaw, Measure.map_apply measurable_binarySpinalAssemble,
      hpre, Measure.prod_prod, fieldLaw, Measure.infinitePi_pi _ (fun k _ => hM k),
      Measure.infinitePi_pi _ (fun v _ => ht v), Finset.prod_map]
    · congr 1
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Fin.valEmbedding_apply, M, k.isLt, dite_eq_left]
      exact binarySpinalMarkedStepLaw_litter_slice u[k.val] (hT (e k))
    · exact ((MeasurableSet.pi s.countable_toSet fun v _ => ht v).preimage
        measurable_fst).inter (measurableSet_eq_fun
          ((measurable_binarySpinalSpineAddress u.length).comp measurable_snd) measurable_const)
  let F (v : Address) : Reproduction → ℝ≥0∞ := (T v).indicator fun r =>
    if v ∈ anc then binarySpinalMarkedStepWeight (r, u[v.length]!) else 1
  have hF (v : Address) : Measurable (F v) := by
    apply Measurable.indicator _ (hT v)
    by_cases h : v ∈ anc
    · simp only [ite_eq_left h]
      exact measurable_binarySpinalMarkedStepWeight.comp
        (measurable_id.prodMk (measurable_const (a := u[v.length]!)))
    · simp [h, measurable_const]
  have hFa (k : Fin u.length) (r : Reproduction) :
      F (e k) r = (T (e k)).indicator (fun r => binarySpinalMarkedStepWeight (r, u[k.val])) r := by
    have hlen : (e k).length = k := binarySpinalAncestor_length u k
    simp [F, hmem k, hlen, k.isLt]
  have hFo (v : Address) (hv : v ∈ other) (r : Reproduction) :
      F v r = (t v).indicator 1 r := by
    obtain ⟨hv, hna⟩ := Finset.mem_sdiff.mp hv
    simp [F, T, hv, hna, Pi.one_def]
  have hprod (ω : ReproductionField) :
      ((s : Set Address).pi t).indicator
          (fun ω => binarySpinal_criticalTiltedVertexWeight x u.length ω u) ω =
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
    have hw : binarySpinal_criticalTiltedVertexWeight x u.length ω u =
        ∏ k : Fin u.length, binarySpinalMarkedStepWeight (ω (e k), u[k.val]) :=
      binarySpinal_tiltedVertexWeight_prod x ω u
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
  rw [binarySpinal_fieldLaw_lintegral_prod _ _ hF, Finset.prod_union hdisj, Finset.prod_map]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp_rw [hFa, lintegral_indicator (hT (e k))]
  · refine Finset.prod_congr rfl fun v hv => ?_
    simp_rw [hFo v hv, lintegral_indicator_one (ht v)]

private abbrev BinarySpinalOutside (u : Address) := {v : Address // ¬ u <+: v}

private def binarySpinalOutsideField (u : Address) (ω : ReproductionField) :
    BinarySpinalOutside u → Reproduction :=
  fun v => ω v.val

private theorem measurable_binarySpinalOutsideField (u : Address) : Measurable (binarySpinalOutsideField u) :=
  Measurable.of_eval fun v => measurable_pi_apply v.val

private theorem binarySpinal_tiltedLaw_selection_outside (x : ℝ) (u : Address)
    (A : Set (BinarySpinalOutside u → Reproduction)) (hA : MeasurableSet A) :
    binarySpinalTiltedMarkedFieldLaw
        {m | binarySpinalOutsideField u m.1 ∈ A ∧ binarySpinalSpineAddress m.2 u.length = u} =
      ∫⁻ ω in binarySpinalOutsideField u ⁻¹' A,
        binarySpinal_criticalTiltedVertexWeight x u.length ω u
          ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  let _ : IsProbabilityMeasure binarySpinalTiltedMarkedFieldLaw :=
    binarySpinalTiltedMarkedFieldLaw_probability
  let P := binarySpinalTiltedMarkedFieldLaw
  let W : ReproductionField → ℝ≥0∞ := fun ω =>
    binarySpinal_criticalTiltedVertexWeight x u.length ω u
  let E : Set (ReproductionField × (ℕ → ℕ)) := {m | binarySpinalSpineAddress m.2 u.length = u}
  let g : ReproductionField × (ℕ → ℕ) → BinarySpinalOutside u → Reproduction :=
    binarySpinalOutsideField u ∘ Prod.fst
  have hg : Measurable g := (measurable_binarySpinalOutsideField u).comp measurable_fst
  have hset (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
      ((P.restrict E).map g) B =
        P {m | binarySpinalOutsideField u m.1 ∈ B ∧ binarySpinalSpineAddress m.2 u.length = u} := by
    rw [Measure.map_apply hg hB, Measure.restrict_apply (hg hB)]
    rfl
  have hR (B : Set (BinarySpinalOutside u → Reproduction)) (hB : MeasurableSet B) :
      (((fieldLaw sharedShiftCriticalBinaryLaw).withDensity W).map (binarySpinalOutsideField u)) B =
        ∫⁻ ω in binarySpinalOutsideField u ⁻¹' B, W ω
          ∂fieldLaw sharedShiftCriticalBinaryLaw := by
    rw [Measure.map_apply (measurable_binarySpinalOutsideField u) hB, withDensity_apply _
      (measurable_binarySpinalOutsideField u hB)]
  let C := squareCylinders (fun _ : BinarySpinalOutside u => {B : Set Reproduction | MeasurableSet B})
  have hC (B : Set (BinarySpinalOutside u → Reproduction)) (hB : B ∈ C) :
      ((P.restrict E).map g) B =
        (((fieldLaw sharedShiftCriticalBinaryLaw).withDensity W).map (binarySpinalOutsideField u)) B := by
    obtain ⟨s, t, ht, rfl⟩ := hB
    have ht' (i : BinarySpinalOutside u) : MeasurableSet (t i) := ht i (Set.mem_univ _)
    let e : BinarySpinalOutside u ↪ Address := ⟨Subtype.val, Subtype.val_injective⟩
    let T (v : Address) : Set Reproduction := if hv : ¬ u <+: v then t ⟨v, hv⟩ else Set.univ
    have hT (v : Address) : MeasurableSet (T v) := by
      by_cases hv : ¬ u <+: v
      · simpa only [T, dite_eq_left hv] using ht' ⟨v, hv⟩
      · simpa only [T, dite_eq_right hv] using MeasurableSet.univ
    have hpre : binarySpinalOutsideField u ⁻¹' (s : Set (BinarySpinalOutside u)).pi t =
        (s.map e : Set Address).pi T := by
      ext ω
      constructor
      · intro h v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
        simpa [T, e, i.property, binarySpinalOutsideField] using h i hi
      · intro h i hi
        have hv := h (e i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        simpa [T, e, i.property, binarySpinalOutsideField] using hv
    have hm := MeasurableSet.pi s.countable_toSet (fun i _ => ht' i)
    rw [hset _ hm, hR _ hm, hpre]
    change P {m | m.1 ∈ binarySpinalOutsideField u ⁻¹' (s : Set (BinarySpinalOutside u)).pi t ∧ _} = _
    rw [hpre]
    apply binarySpinal_tiltedLaw_cylinder x u _ T hT
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hv
    exact i.property
  have htotal : (Set.univ : Set (BinarySpinalOutside u → Reproduction)) ∈ C :=
    ⟨∅, fun _ => Set.univ, by simp, by simp⟩
  have heq := ext_of_generate_finite C generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun _ => isPiSystem_measurableSet) (by simp))
    hC (hC _ htotal)
  rw [← hset _ hA, ← hR _ hA, heq]

private theorem binarySpinal_present_congr_depth {ω η : ReproductionField} (u : Address)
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

private def binarySpinalExtendOutside (u : Address) (f : BinarySpinalOutside u → Reproduction) :
    ReproductionField :=
  fun v => if h : ¬ u <+: v then f ⟨v, h⟩ else (0, fun _ => 0)

private theorem measurable_binarySpinalExtendOutside (u : Address) :
    Measurable (binarySpinalExtendOutside u) := by
  apply Measurable.of_eval
  intro v
  by_cases h : ¬ u <+: v
  · simpa [binarySpinalExtendOutside, h] using
      (measurable_pi_apply (⟨v, h⟩ : BinarySpinalOutside u) :
        Measurable (fun f : BinarySpinalOutside u → Reproduction => f ⟨v, h⟩))
  · simp [binarySpinalExtendOutside, h, measurable_const]

private theorem binarySpinal_generationRestriction_extendOutside (u : Address) (ω : ReproductionField) :
    binarySpinal_criticalGenerationRestriction u.length
      (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) =
        binarySpinal_criticalGenerationRestriction u.length ω := by
  let η := binarySpinalExtendOutside u (binarySpinalOutsideField u ω)
  have heq (v : Address) (hv : v.length < u.length) : η v = ω v := by
    have hp : ¬ u <+: v := fun h => (not_le_of_gt hv) h.length_le
    simp [η, binarySpinalExtendOutside, binarySpinalOutsideField, hp]
  change binarySpinal_criticalGenerationRestriction u.length η = _
  funext v
  by_cases hv : v.length < u.length
  · have hp := binarySpinal_present_congr_depth (ω := η) (η := ω) v
      (fun w hw => heq w (hw.trans hv))
    simp [binarySpinal_criticalGenerationRestriction, hv, hp, heq v hv]
  · simp [binarySpinal_criticalGenerationRestriction, hv]

private theorem binarySpinal_tiltedLaw_generation_selection (x : ℝ) (n : ℕ) (u : Address)
    (A : Set ReproductionField)
    (hA : MeasurableSet[binarySpinal_criticalGenerationMeasurableSpace n] A) :
    binarySpinalTiltedMarkedFieldLaw {m | m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} =
      ∫⁻ ω in A, binarySpinal_criticalTiltedVertexWeight x n ω u
        ∂fieldLaw sharedShiftCriticalBinaryLaw := by
  by_cases hu : u.length = n
  · subst n
    obtain ⟨B, hB, rfl⟩ := hA
    let g := binarySpinal_criticalGenerationRestriction u.length ∘ binarySpinalExtendOutside u
    have hg : Measurable g := (binarySpinal_measurable_criticalGenerationRestriction u.length).comp
      (measurable_binarySpinalExtendOutside u)
    have hpre : binarySpinalOutsideField u ⁻¹' (g ⁻¹' B) =
        binarySpinal_criticalGenerationRestriction u.length ⁻¹' B := by
      ext ω
      change binarySpinal_criticalGenerationRestriction u.length
        (binarySpinalExtendOutside u (binarySpinalOutsideField u ω)) ∈ B ↔ _
      rw [binarySpinal_generationRestriction_extendOutside]
      rfl
    convert binarySpinal_tiltedLaw_selection_outside x u (g ⁻¹' B) (hg hB) using 2
    · ext m
      change (_ ∧ _) ↔ (m.1 ∈ binarySpinalOutsideField u ⁻¹' (g ⁻¹' B) ∧ _)
      rw [hpre]
    · rw [hpre]
  · have hset : {m : ReproductionField × (ℕ → ℕ) |
        m.1 ∈ A ∧ binarySpinalSpineAddress m.2 n = u} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, hm⟩
      exact hu (hm ▸ binarySpinal_length_spineAddress m.2 n)
    simp [hset, binarySpinal_criticalTiltedVertexWeight, hu]

end BGW.BranchingRandomWalk
