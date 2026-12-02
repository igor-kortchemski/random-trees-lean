/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryDerivativeMartingaleAuxDensity
import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxExplore
import BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxRational

/-!
# Finite explorations of critical `d`-ary stopping lines

A finite exploration fixes the interior of a stopping line; the subtrees hanging from its boundary
are independent original fields, so the field law restricted to the exploration event is a product
of the explored part and the descendant subtree laws. Integrating the killed renewal density
against that product gives the conditional-expectation identity used to remove the barrier.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite
open CriticalDaryDerivativeMartingaleAux
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

section CriticalDary

variable {d : ℕ} {hd : 2 ≤ d}


set_option hygiene false in
local notation "μ" => fieldLaw (sharedShiftCriticalDaryLaw d hd)

set_option hygiene false in
local notation "ρ" => sharedShiftCriticalTilt d

set_option hygiene false in
local notation "c" => (1 - sharedShiftCriticalTilt d)

namespace CriticalDaryStoppedLine

open Function ProbabilityTheory
open scoped Classical
open CriticalBinaryStoppedLine

set_option hygiene false in
local notation "R" => barrierRenewal d

set_option hygiene false in
local notation "W" => upperVertex d

set_option hygiene false in
local notation "D" => upperDensity d

private theorem present_append_iff (ω : ReproductionField) (u v : Address) :
    Present (tree ω) (u ++ v) ↔
      Present (tree ω) u ∧ Present (tree (criticalDescendantField ω u)) v := by
  induction u generalizing ω with
  | nil => simp [criticalDescendantField]
  | cons j u ih =>
    by_cases hj : 1 ≤ j ∧ j ≤ (ω []).1
    · simp only [List.cons_append, present_cons, degree_tree, hj.1, hj.2, true_and,
        child_tree_eq ω hj, criticalDescendantField_cons]
      exact ih _
    · simp only [List.cons_append, present_cons, degree_tree, criticalDescendantField_cons]
      tauto

private theorem position_append (x : ℝ) (ω : ReproductionField) (u v : Address) :
    position x ω (u ++ v) =
      position (position x ω u) (criticalDescendantField ω u) v := by
  induction u generalizing x ω with
  | nil => rfl
  | cons j u ih =>
    simp only [List.cons_append, position_cons, criticalDescendantField_cons]
    exact ih _ _

private theorem position_append_zero (ω : ReproductionField) (u v : Address) :
    position 0 ω (u ++ v) =
      position 0 ω u + position 0 (criticalDescendantField ω u) v := by
  rw [position_append, position_translate]

private theorem upperPath_append_iff (a : ℝ) (ω : ReproductionField) (u v : Address) :
    (∀ k ≤ (u ++ v).length, position 0 ω ((u ++ v).take k) < a) ↔
      (∀ k ≤ u.length, position 0 ω (u.take k) < a) ∧
      (∀ k ≤ v.length, position 0 (criticalDescendantField ω u) (v.take k) <
        a - position 0 ω u) := by
  have hl (k : ℕ) (hk : k ≤ u.length) : (u ++ v).take k = u.take k :=
    List.take_append_of_le_length hk
  have hr (k : ℕ) : (u ++ v).take (u.length + k) = u ++ v.take k := by
    simp [List.take_append]
  constructor
  · intro h
    refine ⟨fun k hk => hl k hk ▸ h k (by simp; omega), ?_⟩
    intro k hk
    have hh := h (u.length + k) (by simp [hk])
    rw [hr, position_append_zero] at hh
    linarith
  · rintro ⟨hu, hv⟩ k hk
    by_cases hku : k ≤ u.length
    · rw [hl k hku]
      exact hu k hku
    · have he : k = u.length + (k - u.length) := by omega
      have hkv : k - u.length ≤ v.length := by simp at hk; omega
      nth_rw 1 [he]
      rw [hr, position_append_zero]
      have hh := hv _ hkv
      linarith

private theorem upperVertex_append (hd : 2 ≤ d) (a : ℝ) (ω : ReproductionField) (u v : Address)
    (n : ℕ) (hn : u.length ≤ n) :
    W a n ω (u ++ v) =
      W a u.length ω u *
        W (a - position 0 ω u) (n - u.length) (criticalDescendantField ω u) v := by
  have hl : (u ++ v).length = n ↔ v.length = n - u.length := by simp; omega
  simp only [upperVertex, tiltedVertexWeight, hl, present_append_iff,
    upperPath_append_iff, position_append_zero, sub_zero, true_and]
  by_cases hp : v.length = n - u.length ∧ Present (tree ω) u ∧
      Present (tree (criticalDescendantField ω u)) v
  · obtain ⟨hlen, hu, hv⟩ := hp
    rw [ite_eq_left (And.intro hlen (And.intro hu hv)), ite_eq_left hu,
      ite_eq_left (And.intro hlen hv)]
    by_cases hU : ∀ k ≤ u.length, position 0 ω (u.take k) < a
    · by_cases hV : ∀ k ≤ v.length,
          position 0 (criticalDescendantField ω u) (v.take k) < a - position 0 ω u
      · rw [ite_eq_left (And.intro hU hV), ite_eq_left hU, ite_eq_left hV]
        have ha : 0 < a := by simpa using hU 0 (Nat.zero_le _)
        have hgap : 0 < a - position 0 ω u :=
          sub_pos.mpr (by simpa only [List.take_length] using hU u.length le_rfl)
        have hR := barrierRenewal_pos hd hgap.le
        have hRa := barrierRenewal_pos hd ha.le
        rw [mul_add, Real.exp_add, mul_mul_mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (div_nonneg hR.le hRa.le)]
        congr 2
        rw [sub_add_eq_sub_sub]
        field_simp [hR.ne']
      · rw [ite_eq_right (not_and_of_not_right _ hV), ite_eq_right hV]
        simp
    · rw [ite_eq_right (not_and_of_not_left _ hU), ite_eq_right hU]
      simp
  · rw [ite_eq_right hp]
    by_cases hu : Present (tree ω) u
    · have hv : ¬ (v.length = n - u.length ∧ Present (tree (criticalDescendantField ω u)) v) :=
        fun h => hp ⟨h.1, hu, h.2⟩
      rw [ite_eq_right hv]
      simp
    · rw [ite_eq_right hu]
      simp

private theorem measurable_descendantField (u : Address) :
    Measurable (fun ω => criticalDescendantField ω u) := by
  apply Measurable.of_eval
  intro v
  simpa only [criticalDescendantField_apply] using measurable_pi_apply (u ++ v)

private theorem measurable_upperVertex_joint (n : ℕ) (u : Address) :
    Measurable (fun p : ℝ × ReproductionField => W p.1 n p.2 u) := by
  have hpos := (measurable_position 0 u).comp
    (measurable_snd : Measurable (Prod.snd : ℝ × ReproductionField → ReproductionField))
  unfold upperVertex tiltedVertexWeight
  apply Measurable.mul
  · apply Measurable.ite _ _ measurable_const
    · by_cases h : u.length = n
      · simp only [h, true_and]
        exact (measurableSet_present u).preimage (measurable_tree.comp measurable_snd)
      · simp [h]
    · exact (Real.measurable_exp.comp (measurable_const.mul
        (hpos.sub measurable_const))).ennreal_ofReal
  · apply Measurable.ite (measurableSet_below u) _ measurable_const
    unfold barrierRenewal
    exact ((measurable_const.add (measurable_const.mul (measurable_fst.sub hpos))).div
      (measurable_const.add (measurable_const.mul measurable_fst))).ennreal_ofReal

private theorem upperDensity_eq_tsum (hd : 2 ≤ d) (a : ℝ) (n : ℕ) (ω : ReproductionField) :
    D a n ω = ∑' u : Address, W a n ω u := by
  by_cases ha : 0 < a
  · exact (tsum_upperVertex hd ha n ω).symm
  · have hpath (u : Address) :
        ¬ ∀ k ≤ u.length, position 0 ω (u.take k) < a := by
      intro h
      exact ha (by simpa using h 0 (Nat.zero_le _))
    simp [upperDensity,
      upperVertex,
      upperTruncated, tiltedVertexWeight, hpath]

private theorem measurable_upperDensity_joint (hd : 2 ≤ d) (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => D p.1 n p.2) := by
  rw [show (fun p : ℝ × ReproductionField => D p.1 n p.2) =
    fun p => ∑' u : Address, W p.1 n p.2 u from
      funext fun p => upperDensity_eq_tsum hd p.1 n p.2]
  exact Measurable.tsum fun u => measurable_upperVertex_joint n u

private theorem boundary_vertex_eq_fill (a : ℝ) (I : Finset Address) (u : boundary I)
    (ω : ReproductionField) :
    W a u.val.length ω u.val = W a u.val.length (fillInterior I (readInterior I ω)) u.val := by
  have he (k : ℕ) (hk : k < u.val.length) :
      ω (u.val.take k) = fillInterior I (readInterior I ω) (u.val.take k) := by
    simp only [fillInterior, dite_eq_left (u.property.2 k hk), readInterior]
  simp only [upperVertex, tiltedVertexWeight,
    (strictAncestor_congr u.val he).1, (strictAncestor_congr u.val he).2,
    prefix_position_congr u.val he]

private theorem boundary_position_eq_fill (I : Finset Address) (u : boundary I)
    (ω : ReproductionField) :
    position 0 ω u.val = position 0 (fillInterior I (readInterior I ω)) u.val := by
  apply (strictAncestor_congr u.val ?_).2
  intro k hk
  simp only [fillInterior, dite_eq_left (u.property.2 k hk), readInterior]

private theorem upperDensity_mean {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫⁻ ω, D a n ω ∂μ) = 1 := by
  obtain ⟨Q, hQ, hD⟩ := upperDensity_law hd ha
  let _ := hQ
  exact density_lintegral hd hD n

private theorem lintegral_prod_eq_left {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {J : Measure X} {ν : Measure Y} [SFinite J] [SFinite ν] {B : Set X}
    {K : X × Y → ℝ≥0∞} {H : X → ℝ≥0∞} (hK : Measurable K)
    (huv : ∀ x, (∫⁻ y, K (x, y) ∂ν) = H x) :
    (∫⁻ p in B ×ˢ Set.univ, K p ∂J.prod ν) = ∫⁻ x in B, H x ∂J := by
  rw [setLIntegral_prod (s := B) (t := Set.univ) K hK.aemeasurable]
  simp only [Measure.restrict_univ]
  exact lintegral_congr huv

private theorem lintegral_prod_fst_roundtrip {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {J : Measure X} {ν : Measure Y} [SFinite J]
    [IsProbabilityMeasure ν] {B : Set X} {H : X → ℝ≥0∞}
    (hH : Measurable (fun p : X × Y => H p.1)) :
    (∫⁻ x in B, H x ∂J) = ∫⁻ p in B ×ˢ Set.univ, H p.1 ∂J.prod ν := by
  rw [setLIntegral_prod (s := B) (t := Set.univ) (fun p => H p.1) hH.aemeasurable]
  simp only [Measure.restrict_univ, MeasureTheory.lintegral_const, measure_univ, mul_one]

private theorem setLIntegral_interiorProd (d : ℕ) (hd : 2 ≤ d) (I : Finset Address)
    (u : boundary I) (hI : ∀ w ∈ I, ∀ k, w.take k ∈ I)
    (B : Set (↥(I : Set Address) → Reproduction)) (hB : MeasurableSet B)
    (f : (↥(I : Set Address) → Reproduction) × ReproductionField → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ ω in readInterior I ⁻¹' B,
        f (readInterior I ω, criticalDescendantField ω u.val) ∂μ) =
      ∫⁻ p in B ×ˢ Set.univ, f p ∂
        (Measure.infinitePi fun _ : (I : Set Address) =>
          sharedShiftCriticalDaryLaw d hd).prod μ := by
  let J := Measure.infinitePi fun _ : (I : Set Address) => sharedShiftCriticalDaryLaw d hd
  let F (ω : ReproductionField) := (readInterior I ω, criticalDescendantField ω u.val)
  have hF : Measurable F := (measurable_readInterior I).prodMk
    (measurable_descendantField u.val)
  have hmap : Measure.map F μ = J.prod μ :=
    interior_subtree_law (sharedShiftCriticalDaryLaw d hd) I u hI
  have hpre : F ⁻¹' (B ×ˢ (Set.univ : Set ReproductionField)) = readInterior I ⁻¹' B := by
    ext ω
    simp [F]
  rw [← hpre, ← lintegral_map hf hF, ← Measure.restrict_map hF
    (hB.prod MeasurableSet.univ), hmap]

private theorem measurable_descendantKernel (hd : 2 ≤ d) (a : ℝ)
    (I : Finset Address) (u : boundary I)
    (n : ℕ) : Measurable (fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      W a u.val.length (fillInterior I p.1) u.val *
        D (a - position 0 (fillInterior I p.1) u.val) (n - u.val.length) p.2) := by
  have hH : Measurable (fun x : ↥(I : Set Address) → Reproduction =>
      W a u.val.length (fillInterior I x) u.val) :=
    ((measurable_upperVertex d a u.val.length u.val).mono
      (criticalGenerationMeasurableSpace_le _) le_rfl).comp (measurable_fillInterior I)
  have hb : Measurable (fun x : ↥(I : Set Address) → Reproduction =>
      a - position 0 (fillInterior I x) u.val) :=
    measurable_const.sub ((measurable_position 0 u.val).comp (measurable_fillInterior I))
  have hpair : Measurable (fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      (a - position 0 (fillInterior I p.1) u.val, p.2)) :=
    (hb.comp measurable_fst).prodMk measurable_snd
  have hDjoint : Measurable (fun p : ℝ × ReproductionField =>
      D p.1 (n - u.val.length) p.2) := measurable_upperDensity_joint hd _
  have hD := hDjoint.comp hpair
  change Measurable (fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
    D (a - position 0 (fillInterior I p.1) u.val) (n - u.val.length) p.2) at hD
  exact Measurable.mul (f := fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      W a u.val.length (fillInterior I p.1) u.val)
    (g := fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      D (a - position 0 (fillInterior I p.1) u.val) (n - u.val.length) p.2)
    (hH.comp measurable_fst) hD

private theorem lintegral_descendantKernel (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (I : Finset Address) (u : boundary I) (n : ℕ)
    (x : ↥(I : Set Address) → Reproduction) :
    (∫⁻ y, W a u.val.length (fillInterior I x) u.val *
        D (a - position 0 (fillInterior I x) u.val) (n - u.val.length) y ∂μ) =
      W a u.val.length (fillInterior I x) u.val := by
  let b (z : ↥(I : Set Address) → Reproduction) :=
    a - position 0 (fillInterior I z) u.val
  let H (z : ↥(I : Set Address) → Reproduction) := W a u.val.length (fillInterior I z) u.val
  change (∫⁻ y, H x * D (b x) (n - u.val.length) y ∂μ) = H x
  by_cases h : 0 < b x
  · rw [lintegral_const_mul _ ((measurable_upperDensity_gen hd h _).mono
      (criticalGenerationMeasurableSpace_le _) le_rfl), upperDensity_mean h, mul_one]
  · have hh : H x = 0 := by
      have hnpath : ¬ ∀ k ≤ u.val.length,
          position 0 (fillInterior I x) (u.val.take k) < a := by
        intro ht
        exact h (sub_pos.mpr (by simpa only [List.take_length] using ht u.val.length le_rfl))
      simp [H, upperVertex, hnpath]
    simp [hh]

private theorem setLIntegral_boundary_descendants (a : ℝ) (I : Finset Address) (u : boundary I)
    (hI : ∀ w ∈ I, ∀ k, w.take k ∈ I) (n : ℕ) (hn : u.val.length ≤ n)
    (B : Set (↥(I : Set Address) → Reproduction)) (hB : MeasurableSet B) :
    (∫⁻ ω in readInterior I ⁻¹' B, ∑' v : Address, W a n ω (u.val ++ v) ∂μ) =
      ∫⁻ ω in readInterior I ⁻¹' B, W a u.val.length ω u.val ∂μ := by
  let J := Measure.infinitePi fun _ : (I : Set Address) => sharedShiftCriticalDaryLaw d hd
  let F (ω : ReproductionField) := (readInterior I ω, criticalDescendantField ω u.val)
  let b (x : ↥(I : Set Address) → Reproduction) := a - position 0 (fillInterior I x) u.val
  let H (x : ↥(I : Set Address) → Reproduction) := W a u.val.length (fillInterior I x) u.val
  let K (p : (↥(I : Set Address) → Reproduction) × ReproductionField) :=
    H p.1 * D (b p.1) (n - u.val.length) p.2
  have hH : Measurable H := ((measurable_upperVertex d a u.val.length u.val).mono
    (criticalGenerationMeasurableSpace_le _) le_rfl).comp (measurable_fillInterior I)
  have hb : Measurable b :=
    measurable_const.sub ((measurable_position 0 u.val).comp (measurable_fillInterior I))
  have hK : Measurable K := measurable_descendantKernel hd a I u n
  have hchange {f : (↥(I : Set Address) → Reproduction) × ReproductionField → ℝ≥0∞}
      (hf : Measurable f) :
      (∫⁻ ω in readInterior I ⁻¹' B, f (F ω) ∂μ) =
        ∫⁻ p in B ×ˢ Set.univ, f p ∂J.prod μ :=
    setLIntegral_interiorProd d hd I u hI B hB f hf
  have hHfst : Measurable (fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      H p.1) := hH.comp measurable_fst
  have huv (x : ↥(I : Set Address) → Reproduction) :
      (∫⁻ y, K (x, y) ∂μ) = H x :=
    lintegral_descendantKernel d hd a I u n x
  calc
    _ = ∫⁻ ω in readInterior I ⁻¹' B, K (F ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [K, F, H, b, ← boundary_vertex_eq_fill a I u ω,
        ← boundary_position_eq_fill I u ω, upperDensity_eq_tsum hd]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun v => upperVertex_append hd a ω u.val v n hn
    _ = ∫⁻ p in B ×ˢ Set.univ, K p ∂J.prod μ := hchange hK
    _ = ∫⁻ x in B, H x ∂J := lintegral_prod_eq_left hK huv
    _ = ∫⁻ p in B ×ˢ Set.univ, H p.1 ∂J.prod μ := by
      exact lintegral_prod_fst_roundtrip hHfst
    _ = _ := by
      rw [← hchange hHfst]
      apply lintegral_congr
      intro ω
      exact (boundary_vertex_eq_fill a I u ω).symm

private def lowerMass (d : ℕ) (a t : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
  ∑' u : Address, (lowerLine t ω).indicator (fun u => W a u.length ω u) u

private theorem lowerLine_congr {t : ℝ} {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) :
    u ∈ lowerLine t ω ↔ u ∈ lowerLine t η := by
  simp only [lowerLine, Set.mem_ofPred_eq, (strictAncestor_congr u h).1,
    prefix_position_congr u h, (strictAncestor_congr u h).2]

private theorem lowerLine_observe (t : ℝ) (ω : ReproductionField) (u : Address) :
    u ∈ lowerLine t (observe t ω) ↔ u ∈ lowerLine t ω := by
  constructor
  · intro h
    exact (lowerLine_congr u (observe_agrees_on_ancestors h.1)).mp h
  · intro h
    apply (lowerLine_congr u ?_).mpr h
    intro k hk
    apply ite_eq_left
    rw [lowerInterior_iff]
    refine ⟨CriticalBinaryStoppedLine.present_take h.1 k, fun j hj => ?_⟩
    rw [List.length_take_of_le hk.le] at hj
    rw [List.take_take, Nat.min_eq_left hj]
    exact h.2.1 j (hj.trans_lt hk)

private theorem measurableSet_lowerLine (t : ℝ) (u : Address) :
    MeasurableSet {ω | u ∈ lowerLine t ω} := by
  rw [show {ω | u ∈ lowerLine t ω} =
    (tree ⁻¹' {T | Present T u}) ∩
      (⋂ k : ℕ, ⋂ _ : k < u.length, {ω | -t ≤ position 0 ω (u.take k)}) ∩
      {ω | position 0 ω u < -t} by
    ext ω
    simp [lowerLine, and_assoc]]
  exact (((measurableSet_present u).preimage measurable_tree).inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (measurable_position _ _))).inter
        (measurableSet_lt (measurable_position _ _) measurable_const)

private theorem measurable_lowerMass (d : ℕ) (a t : ℝ) :
    Measurable[lowerFiltration t] (lowerMass d a t) := by
  have hm : Measurable (lowerMass d a t) := Measurable.tsum fun u => by
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_lowerLine t u)
      ((measurable_upperVertex d a u.length u).mono
        (criticalGenerationMeasurableSpace_le _) le_rfl) measurable_const
  have he : lowerMass d a t = lowerMass d a t ∘ observe t := by
    funext ω
    apply tsum_congr
    intro u
    by_cases h : u ∈ lowerLine t (observe t ω)
    · have ha := observe_agrees_on_ancestors h.1
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem ((lowerLine_observe t ω u).mp h),
        upperVertex, tiltedVertexWeight, (strictAncestor_congr u ha).1,
        (strictAncestor_congr u ha).2, prefix_position_congr u ha]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt (lowerLine_observe t ω u).mpr h)]
  rw [he]
  exact hm.comp (comap_measurable (observe t))

private theorem lowerMass_eq_boundary (d : ℕ) (a t : ℝ) (I : Finset Address)
    {ω : ReproductionField}
    (hω : ω ∈ interiorCell t I) :
    lowerMass d a t ω = ∑' u : boundary I, W a u.val.length ω u.val := by
  let f (u : Address) := W a u.length ω u
  change _ = ∑' u : boundary I, f u.val
  rw [tsum_subtype]
  apply tsum_congr
  intro u
  by_cases h : Present (tree ω) u
  · simp only [f, Set.indicator_apply, lowerLine_iff_boundary hω, h, and_true]
  · simp [f, Set.indicator_apply, lowerLine_iff_boundary hω, h, upperVertex,
      tiltedVertexWeight]

private theorem upperDensity_eq_boundary_descendants (hd : 2 ≤ d) (a : ℝ) (I : Finset Address)
    (n : ℕ) (hn : I.sup List.length < n) (ω : ReproductionField) :
    D a n ω = ∑' u : boundary I, ∑' v : Address, W a n ω (u.val ++ v) := by
  let e : boundary I × Address → Address := fun p => p.1.val ++ p.2
  have he : Injective e := boundary_append_injective I
  have hs : support (fun u => W a n ω u) ⊆ Set.range e := by
    intro v hv
    have hl : v.length = n := by
      by_contra h
      exact hv (by simp [upperVertex, tiltedVertexWeight, h])
    have hI : v ∉ I := fun h => (not_lt_of_ge (hl ▸ Finset.le_sup h)) hn
    obtain ⟨u, p, hp⟩ := exists_boundary_prefix hI
    exact ⟨(u, p), hp⟩
  rw [← ENNReal.tsum_prod]
  calc
    D a n ω = ∑' u : Address, W a n ω u := upperDensity_eq_tsum hd a n ω
    _ = ∑' u : Set.range e, W a n ω u.val :=
        (tsum_subtype_eq_of_support_subset hs).symm
    _ = _ := ((Equiv.ofInjective e he).tsum_eq fun u => W a n ω u.val).symm

/-- The empty interior has the root as its only boundary address. This cell also covers
negative thresholds, where the identity reduces to the mean of the generation density. -/
private theorem setLIntegral_lowerMass_cell (d : ℕ) (hd : 2 ≤ d) (a t : ℝ)
    (I : Finset Address)
    {A : Set ReproductionField} (hA : MeasurableSet A)
    (n : ℕ) (hn : I.sup List.length < n) :
    let E := interiorCell t I ∩ observe t ⁻¹' A
    (∫⁻ ω in E, lowerMass d a t ω ∂μ) = ∫⁻ ω in E, D a n ω ∂μ := by
  let E := interiorCell t I ∩ observe t ⁻¹' A
  change (∫⁻ ω in E, lowerMass d a t ω ∂μ) = ∫⁻ ω in E, D a n ω ∂μ
  by_cases hex : E.Nonempty
  · have hE : MeasurableSet E := (measurableSet_interiorCell t I).inter
      ((measurable_observe t) hA)
    obtain ⟨ω, hω⟩ := hex
    have hI := interior_prefix_closed (show ω ∈ interiorCell t I from hω.1)
    have hw (m : ℕ) (u : Address) : Measurable (fun η => W a m η u) :=
      (measurable_upperVertex d a m u).mono (criticalGenerationMeasurableSpace_le _) le_rfl
    calc
      _ = ∫⁻ η in E, ∑' u : boundary I, W a u.val.length η u.val ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict hE] with η hη
        exact lowerMass_eq_boundary d a t I (show η ∈ interiorCell t I from hη.1)
      _ = ∑' u : boundary I, ∫⁻ η in E, W a u.val.length η u.val ∂μ :=
        lintegral_tsum fun u => (hw _ _).aemeasurable
      _ = ∑' u : boundary I, ∫⁻ η in E, ∑' v : Address, W a n η (u.val ++ v) ∂μ := by
        apply tsum_congr
        intro u
        have hl := (boundary_length_le I u).trans (Nat.succ_le_of_lt hn)
        simp only [E, interiorCell_inter_preimage]
        exact (setLIntegral_boundary_descendants a I u hI n hl _
          ((measurable_fillInterior I) ((measurableSet_interiorCell t I).inter hA))).symm
      _ = ∫⁻ η in E, D a n η ∂μ := by
        let g (u : boundary I) (η : ReproductionField) :=
          ∑' v : Address, W a n η (u.val ++ v)
        have hg (u : boundary I) : AEMeasurable (g u) (Measure.restrict μ E) :=
          (Measurable.tsum fun v => hw n (u.val ++ v)).aemeasurable
        have he (η : ReproductionField) : D a n η = ∑' u : boundary I, g u η :=
          upperDensity_eq_boundary_descendants hd a I n hn η
        simp_rw [he]
        exact (lintegral_tsum hg).symm
  · simp [Set.not_nonempty_iff_eq_empty.mp hex]

private theorem ae_totalSurvivingProgeny_ne_top_dary (x : ℝ) :
    ∀ᵐ ω ∂μ, totalSurvivingProgeny x ω ≠ ⊤ := by
  by_cases hx : 0 ≤ x
  · have hm : 1 < (offspringMean (Measure.dirac d)).toReal := by
      norm_num [offspringMean]
      exact_mod_cast (show 1 < d by omega)
    have hmean : offspringMean (Measure.dirac d) = (d : ℝ≥0∞) := by
      simp [offspringMean]
    have hI : exponentialIntensity (sharedShiftCriticalDaryLaw d hd) ρ = 1 :=
      (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    have : IsProbabilityMeasure (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) ρ) :=
      isProbabilityMeasure_tiltedStepLaw_of_eq_one _ hI
    have hwalk : ∀ᵐ ξ ∂Measure.infinitePi (fun _ : ℕ =>
        tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) ρ),
        firstNegative (walkPositions x ξ) ≠ ⊤ := by
      simpa only [sharedShiftCriticalDaryLaw, hmean] using
        critical_firstNegative_ne_top_ae (Measure.dirac d) hm hx
    exact ae_totalSurvivingProgeny_ne_top_of_tendsto _ x
      (tendsto_lintegral_card_survivingGeneration _
        (sharedShiftCriticalTilt_pos (by
          rw [ENNReal.toReal_natCast]
          exact_mod_cast (show 1 < d by omega))).le hI hwalk)
  · exact Filter.Eventually.of_forall fun ω => by
      rw [totalSurvivingProgeny_eq_zero_of_neg (lt_of_not_ge hx)]
      exact ENNReal.zero_ne_top

private theorem setLIntegral_lowerMass_limit (d : ℕ) (hd : 2 ≤ d) (a t : ℝ) (ha : 0 < a)
    {Z : ReproductionField → ℝ} (hZ : Integrable Z μ) (hZpos : 0 ≤ᵐ[μ] Z)
    (hlim : ∀ s : Set ReproductionField,
      Tendsto (fun n => ∫ ω in s, (D a n ω).toReal ∂μ) atTop
        (𝓝 (∫ ω in s, Z ω ∂μ)))
    (A : Set ReproductionField) (hA : MeasurableSet A) :
    (∫⁻ ω in observe t ⁻¹' A, lowerMass d a t ω ∂μ) =
      ∫⁻ ω in observe t ⁻¹' A, ENNReal.ofReal (Z ω) ∂μ := by
  let E (I : Finset Address) := interiorCell t I ∩ observe t ⁻¹' A
  have hE (I : Finset Address) : MeasurableSet (E I) :=
    (measurableSet_interiorCell t I).inter ((measurable_observe t) hA)
  have hpair : Pairwise (Disjoint on E) := by
    intro I J hIJ
    apply Set.disjoint_left.mpr
    intro ω hω hω'
    exact hIJ (Finset.coe_injective (hω.1.symm.trans hω'.1))
  have hcover : (⋃ I, E I) =ᵐ[μ] observe t ⁻¹' A := by
    filter_upwards [ae_totalSurvivingProgeny_ne_top_dary (x := t)] with ω hω
    have hf := lowerInterior_finite hω
    change (ω ∈ ⋃ I, E I) = _
    simp only [Set.mem_iUnion, eq_iff_iff]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨hf.toFinset, hf.coe_toFinset.symm, h⟩⟩
  have hm := (measurable_lowerMass d a t).mono (lowerFiltration.le t) le_rfl
  rw [← Measure.restrict_congr_set hcover, lintegral_iUnion hE hpair, lintegral_iUnion hE hpair]
  apply tsum_congr
  intro I
  have hfin (n : ℕ) : (∫⁻ ω in E I, D a n ω ∂μ) ≠ ⊤ := by
    have hf : (∫⁻ ω, D a n ω ∂μ) ≠ ⊤ := by
      rw [upperDensity_mean ha n]
      exact ENNReal.one_ne_top
    exact ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)
  have hfinite : (∫⁻ ω in E I, lowerMass d a t ω ∂μ) ≠ ⊤ :=
    (setLIntegral_lowerMass_cell d hd a t I hA _ (Nat.lt_succ_self _)).trans_ne (hfin _)
  have hconst : ∀ᶠ n in atTop, (∫ ω in E I, (D a n ω).toReal ∂μ) =
      ∫ ω in E I, (lowerMass d a t ω).toReal ∂μ := by
    filter_upwards [eventually_gt_atTop (I.sup List.length)] with n hn
    have hmd := (measurable_upperDensity_gen hd ha n).mono
      (criticalGenerationMeasurableSpace_le _) le_rfl
    rw [integral_toReal hmd.aemeasurable (ae_lt_top hmd (hfin n)),
      integral_toReal hm.aemeasurable (ae_lt_top hm hfinite),
      setLIntegral_lowerMass_cell d hd a t I hA n hn]
  have he := tendsto_nhds_unique_of_eventuallyEq (hlim (E I)) tendsto_const_nhds hconst
  rw [← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_restrict_of_ae hZpos), he,
    integral_toReal hm.aemeasurable (ae_lt_top hm hfinite), ENNReal.ofReal_toReal hfinite]

private theorem lowerMass_toReal_eq_condExp (d : ℕ) (hd : 2 ≤ d) (a t : ℝ) (ha : 0 < a)
    {Z : ReproductionField → ℝ} (hZ : Integrable Z μ) (hZpos : 0 ≤ᵐ[μ] Z)
    (hlim : ∀ s : Set ReproductionField,
      Tendsto (fun n => ∫ ω in s, (D a n ω).toReal ∂μ) atTop
        (𝓝 (∫ ω in s, Z ω ∂μ))) :
    (fun ω => (lowerMass d a t ω).toReal) =ᵐ[μ] μ[Z | lowerFiltration t] := by
  have hm := measurable_lowerMass d a t
  have hm₀ := hm.mono (lowerFiltration.le t) le_rfl
  have hfin : (∫⁻ ω, lowerMass d a t ω ∂μ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← Set.preimage_univ (f := observe t),
      setLIntegral_lowerMass_limit d hd a t ha hZ hZpos hlim _ MeasurableSet.univ,
      Set.preimage_univ,
      setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hZ hZpos]
    exact ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top hm₀.aemeasurable hfin
  refine ae_eq_condExp_of_forall_setIntegral_eq (lowerFiltration.le t) hZ
    (fun _ _ _ => hi.integrableOn) (fun S hS _ => ?_)
    hm.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hS
  rw [integral_toReal hm₀.aemeasurable (ae_restrict_of_ae (ae_lt_top hm₀ hfin)),
    setLIntegral_lowerMass_limit d hd a t ha hZ hZpos hlim A hA,
    ← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_restrict_of_ae hZpos),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hZpos))]

end CriticalDaryStoppedLine


end CriticalDary

end BGW.BranchingRandomWalk
