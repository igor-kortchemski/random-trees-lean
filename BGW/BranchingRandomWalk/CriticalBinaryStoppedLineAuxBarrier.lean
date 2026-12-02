/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxDensity
import all BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingaleAuxBarrierLimit
import BGW.BranchingRandomWalk.CriticalBinaryDerivativeMartingale
import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxExplore
import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxRational

/-!
# Removing the upper barrier from critical binary stopping lines

The renewal factor is affine in the endpoint on fields that stay strictly below the barrier.
On the first descending line the additive sum is bounded by the renewal sum divided by a
quantity growing linearly in the line threshold. On each finite exploration, the sum in
every sufficiently deep generation has the same set integral as the line mass.
-/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

local notation "μ" => fieldLaw sharedShiftCriticalBinaryLaw
local notation "ρ" => criticalBinaryTilt
local notation "c" => ((1 + criticalBinaryRate) / 2)

namespace CriticalBinaryStoppedLine

open Function ProbabilityTheory
open scoped Classical

local notation "R" => criticalBinaryDerivativeBarrierRenewal
local notation "W" => criticalBinaryDerivativeUpperVertex
local notation "D" => criticalBinaryDerivativeUpperDensity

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

private theorem upperVertex_append (a : ℝ) (ω : ReproductionField) (u v : Address)
    (n : ℕ) (hn : u.length ≤ n) :
    W a n ω (u ++ v) =
      W a u.length ω u *
        W (a - position 0 ω u) (n - u.length) (criticalDescendantField ω u) v := by
  have hl : (u ++ v).length = n ↔ v.length = n - u.length := by simp; omega
  simp only [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hl, present_append_iff,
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
        have hR := criticalBinaryDerivative_barrierRenewal_pos hgap.le
        have hRa := criticalBinaryDerivative_barrierRenewal_pos ha.le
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
  unfold criticalBinaryDerivativeUpperVertex criticalTiltedVertexWeight
  apply Measurable.mul
  · apply Measurable.ite _ _ measurable_const
    · by_cases h : u.length = n
      · simp only [h, true_and]
        exact (measurableSet_present u).preimage (measurable_tree.comp measurable_snd)
      · simp [h]
    · exact (Real.measurable_exp.comp (measurable_const.mul
        (hpos.sub measurable_const))).ennreal_ofReal
  · apply Measurable.ite (criticalBinaryDerivative_measurableSet_below u) _ measurable_const
    unfold criticalBinaryDerivativeBarrierRenewal
    exact ((measurable_const.add (measurable_const.mul (measurable_fst.sub hpos))).div
      (measurable_const.add (measurable_const.mul measurable_fst))).ennreal_ofReal

private theorem measurable_upperDensity_joint (n : ℕ) :
    Measurable (fun p : ℝ × ReproductionField => D p.1 n p.2) :=
  Measurable.tsum fun u => measurable_upperVertex_joint n u

private theorem boundary_vertex_eq_fill (a : ℝ) (I : Finset Address) (u : boundary I)
    (ω : ReproductionField) :
    W a u.val.length ω u.val = W a u.val.length (fillInterior I (readInterior I ω)) u.val := by
  have he (k : ℕ) (hk : k < u.val.length) :
      ω (u.val.take k) = fillInterior I (readInterior I ω) (u.val.take k) := by
    simp only [fillInterior, dite_eq_left (u.property.2 k hk), readInterior]
  simp only [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight,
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
  obtain ⟨Q, hQ, hD⟩ := criticalBinaryDerivative_upperDensity_law ha
  let _ := hQ
  exact criticalBinaryDerivative_density_lintegral (criticalBinaryDerivative_measurable_upperDensity a) hD n

private theorem setLIntegral_boundary_descendants (a : ℝ) (I : Finset Address) (u : boundary I)
    (hI : ∀ w ∈ I, ∀ k, w.take k ∈ I) (n : ℕ) (hn : u.val.length ≤ n)
    (B : Set (↥(I : Set Address) → Reproduction)) (hB : MeasurableSet B) :
    (∫⁻ ω in readInterior I ⁻¹' B, ∑' v : Address, W a n ω (u.val ++ v) ∂μ) =
      ∫⁻ ω in readInterior I ⁻¹' B, W a u.val.length ω u.val ∂μ := by
  let J := Measure.infinitePi fun _ : (I : Set Address) => sharedShiftCriticalBinaryLaw
  let F (ω : ReproductionField) := (readInterior I ω, criticalDescendantField ω u.val)
  let b (x : ↥(I : Set Address) → Reproduction) := a - position 0 (fillInterior I x) u.val
  let H (x : ↥(I : Set Address) → Reproduction) := W a u.val.length (fillInterior I x) u.val
  let K (p : (↥(I : Set Address) → Reproduction) × ReproductionField) :=
    H p.1 * D (b p.1) (n - u.val.length) p.2
  have hF : Measurable F := (measurable_readInterior I).prodMk
    (measurable_descendantField u.val)
  have hH : Measurable H := ((criticalBinaryDerivative_measurable_upperVertex a u.val.length u.val).mono
    (criticalGenerationMeasurableSpace_le _) le_rfl).comp (measurable_fillInterior I)
  have hb : Measurable b :=
    measurable_const.sub ((measurable_position 0 u.val).comp (measurable_fillInterior I))
  have hK : Measurable K := (hH.comp measurable_fst).mul
    ((measurable_upperDensity_joint _).comp ((hb.comp measurable_fst).prodMk measurable_snd))
  have hmap : Measure.map F μ = J.prod μ := interior_subtree_law sharedShiftCriticalBinaryLaw I u hI
  have hpre : F ⁻¹' (B ×ˢ (Set.univ : Set ReproductionField)) = readInterior I ⁻¹' B := by
    ext ω
    simp [F]
  have hchange {f : (↥(I : Set Address) → Reproduction) × ReproductionField → ℝ≥0∞}
      (hf : Measurable f) :
      (∫⁻ ω in readInterior I ⁻¹' B, f (F ω) ∂μ) =
        ∫⁻ p in B ×ˢ Set.univ, f p ∂J.prod μ := by
    rw [← hpre, ← lintegral_map hf hF, ← Measure.restrict_map hF
      (hB.prod MeasurableSet.univ), hmap]
  have hHfst : Measurable (fun p : (↥(I : Set Address) → Reproduction) × ReproductionField =>
      H p.1) := hH.comp measurable_fst
  have huv (x : ↥(I : Set Address) → Reproduction) :
      (∫⁻ y, K (x, y) ∂μ) = H x := by
    by_cases h : 0 < b x
    · change (∫⁻ y, H x * D (b x) (n - u.val.length) y ∂μ) = H x
      rw [lintegral_const_mul _ ((criticalBinaryDerivative_measurable_upperDensity _ _).mono
        (criticalGenerationMeasurableSpace_le _) le_rfl), upperDensity_mean h, mul_one]
    · have hh : H x = 0 := by
        have hnpath : ¬ ∀ k ≤ u.val.length, position 0 (fillInterior I x) (u.val.take k) < a := by
          intro ht
          exact h (sub_pos.mpr (by simpa only [List.take_length] using ht u.val.length le_rfl))
        simp [H, criticalBinaryDerivativeUpperVertex, hnpath]
      simp [K, hh]
  calc
    _ = ∫⁻ ω in readInterior I ⁻¹' B, K (F ω) ∂μ := by
      apply lintegral_congr
      intro ω
      simp only [K, F, H, b, ← boundary_vertex_eq_fill a I u ω,
        ← boundary_position_eq_fill I u ω, criticalBinaryDerivativeUpperDensity]
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun v => upperVertex_append a ω u.val v n hn
    _ = ∫⁻ p in B ×ˢ Set.univ, K p ∂J.prod μ := hchange hK
    _ = ∫⁻ x in B, H x ∂J := by rw [setLIntegral_prod _ hK.aemeasurable]; simp [huv]
    _ = ∫⁻ p in B ×ˢ Set.univ, H p.1 ∂J.prod μ := by
      rw [setLIntegral_prod _ hHfst.aemeasurable]
      simp
    _ = _ := by
      rw [← hchange hHfst]
      apply lintegral_congr
      intro ω
      exact (boundary_vertex_eq_fill a I u ω).symm

private def lowerMass (a t : ℝ) (ω : ReproductionField) : ℝ≥0∞ :=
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
    refine ⟨present_take h.1 k, fun j hj => ?_⟩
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

private theorem measurable_lowerMass (a t : ℝ) : Measurable[lowerFiltration t] (lowerMass a t) := by
  have hm : Measurable (lowerMass a t) := Measurable.tsum fun u => by
    simp only [Set.indicator_apply]
    exact Measurable.ite (measurableSet_lowerLine t u)
      ((criticalBinaryDerivative_measurable_upperVertex a u.length u).mono
        (criticalGenerationMeasurableSpace_le _) le_rfl) measurable_const
  have he : lowerMass a t = lowerMass a t ∘ observe t := by
    funext ω
    apply tsum_congr
    intro u
    by_cases h : u ∈ lowerLine t (observe t ω)
    · have ha := observe_agrees_on_ancestors h.1
      simp only [Set.indicator_of_mem h, Set.indicator_of_mem ((lowerLine_observe t ω u).mp h),
        criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, (strictAncestor_congr u ha).1,
        (strictAncestor_congr u ha).2, prefix_position_congr u ha]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (mt (lowerLine_observe t ω u).mpr h)]
  rw [he]
  exact hm.comp (comap_measurable (observe t))

private theorem lowerMass_eq_boundary (a t : ℝ) (I : Finset Address) {ω : ReproductionField}
    (hω : ω ∈ interiorCell t I) :
    lowerMass a t ω = ∑' u : boundary I, W a u.val.length ω u.val := by
  let f (u : Address) := W a u.length ω u
  change _ = ∑' u : boundary I, f u.val
  rw [tsum_subtype]
  apply tsum_congr
  intro u
  by_cases h : Present (tree ω) u
  · simp only [f, Set.indicator_apply, lowerLine_iff_boundary hω, h, and_true]
  · simp [f, Set.indicator_apply, lowerLine_iff_boundary hω, h, criticalBinaryDerivativeUpperVertex,
      criticalTiltedVertexWeight]

private theorem upperDensity_eq_boundary_descendants (a : ℝ) (I : Finset Address)
    (n : ℕ) (hn : I.sup List.length < n) (ω : ReproductionField) :
    D a n ω = ∑' u : boundary I, ∑' v : Address, W a n ω (u.val ++ v) := by
  let e : boundary I × Address → Address := fun p => p.1.val ++ p.2
  have he : Injective e := boundary_append_injective I
  have hs : support (fun u => W a n ω u) ⊆ Set.range e := by
    intro v hv
    have hl : v.length = n := by
      by_contra h
      exact hv (by simp [criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, h])
    have hI : v ∉ I := fun h => (not_lt_of_ge (hl ▸ Finset.le_sup h)) hn
    obtain ⟨u, p, hp⟩ := exists_boundary_prefix hI
    exact ⟨(u, p), hp⟩
  rw [← ENNReal.tsum_prod]
  calc
    D a n ω = ∑' u : Set.range e, W a n ω u.val :=
      (tsum_subtype_eq_of_support_subset hs).symm
    _ = _ := ((Equiv.ofInjective e he).tsum_eq fun u => W a n ω u.val).symm

/-- The empty interior has the root as its only boundary address. This cell also covers
negative thresholds, where the identity reduces to the mean of the generation density. -/
private theorem setLIntegral_lowerMass_cell (a t : ℝ) (I : Finset Address)
    {A : Set ReproductionField} (hA : MeasurableSet A)
    (n : ℕ) (hn : I.sup List.length < n) :
    let E := interiorCell t I ∩ observe t ⁻¹' A
    (∫⁻ ω in E, lowerMass a t ω ∂μ) = ∫⁻ ω in E, D a n ω ∂μ := by
  let E := interiorCell t I ∩ observe t ⁻¹' A
  change (∫⁻ ω in E, lowerMass a t ω ∂μ) = ∫⁻ ω in E, D a n ω ∂μ
  by_cases hex : E.Nonempty
  · have hE : MeasurableSet E := (measurableSet_interiorCell t I).inter
      ((measurable_observe t) hA)
    obtain ⟨ω, hω⟩ := hex
    have hI := interior_prefix_closed (show ω ∈ interiorCell t I from hω.1)
    have hw (m : ℕ) (u : Address) : Measurable (fun η => W a m η u) :=
      (criticalBinaryDerivative_measurable_upperVertex a m u).mono (criticalGenerationMeasurableSpace_le _) le_rfl
    calc
      _ = ∫⁻ η in E, ∑' u : boundary I, W a u.val.length η u.val ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [self_mem_ae_restrict hE] with η hη
        exact lowerMass_eq_boundary a t I (show η ∈ interiorCell t I from hη.1)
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
          upperDensity_eq_boundary_descendants a I n hn η
        simp_rw [he]
        exact (lintegral_tsum hg).symm
  · simp [Set.not_nonempty_iff_eq_empty.mp hex]

private theorem setLIntegral_lowerMass_limit (a t : ℝ) (ha : 0 < a)
    {Z : ReproductionField → ℝ} (hZ : Integrable Z μ) (hZpos : 0 ≤ᵐ[μ] Z)
    (hlim : ∀ s : Set ReproductionField,
      Tendsto (fun n => ∫ ω in s, (D a n ω).toReal ∂μ) atTop (𝓝 (∫ ω in s, Z ω ∂μ)))
    (A : Set ReproductionField) (hA : MeasurableSet A) :
    (∫⁻ ω in observe t ⁻¹' A, lowerMass a t ω ∂μ) =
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
    filter_upwards [ae_totalSurvivingProgeny_ne_top t] with ω hω
    have hf := lowerInterior_finite hω
    change (ω ∈ ⋃ I, E I) = _
    simp only [Set.mem_iUnion, eq_iff_iff]
    exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨hf.toFinset, hf.coe_toFinset.symm, h⟩⟩
  have hm := (measurable_lowerMass a t).mono (lowerFiltration.le t) le_rfl
  rw [← Measure.restrict_congr_set hcover, lintegral_iUnion hE hpair, lintegral_iUnion hE hpair]
  apply tsum_congr
  intro I
  have hfin (n : ℕ) : (∫⁻ ω in E I, D a n ω ∂μ) ≠ ⊤ := by
    have hf : (∫⁻ ω, D a n ω ∂μ) ≠ ⊤ := by
      rw [upperDensity_mean ha n]
      exact ENNReal.one_ne_top
    exact ne_top_of_le_ne_top hf (setLIntegral_le_lintegral _ _)
  have hfinite : (∫⁻ ω in E I, lowerMass a t ω ∂μ) ≠ ⊤ :=
    (setLIntegral_lowerMass_cell a t I hA _ (Nat.lt_succ_self _)).trans_ne (hfin _)
  have hconst : ∀ᶠ n in atTop, (∫ ω in E I, (D a n ω).toReal ∂μ) =
      ∫ ω in E I, (lowerMass a t ω).toReal ∂μ := by
    filter_upwards [eventually_gt_atTop (I.sup List.length)] with n hn
    have hd := (criticalBinaryDerivative_measurable_upperDensity a n).mono
      (criticalGenerationMeasurableSpace_le _) le_rfl
    rw [integral_toReal hd.aemeasurable (ae_lt_top hd (hfin n)),
      integral_toReal hm.aemeasurable (ae_lt_top hm hfinite),
      setLIntegral_lowerMass_cell a t I hA n hn]
  have he := tendsto_nhds_unique_of_eventuallyEq (hlim (E I)) tendsto_const_nhds hconst
  rw [← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_restrict_of_ae hZpos), he,
    integral_toReal hm.aemeasurable (ae_lt_top hm hfinite), ENNReal.ofReal_toReal hfinite]

private theorem lowerMass_toReal_eq_condExp (a t : ℝ) (ha : 0 < a)
    {Z : ReproductionField → ℝ} (hZ : Integrable Z μ) (hZpos : 0 ≤ᵐ[μ] Z)
    (hlim : ∀ s : Set ReproductionField,
      Tendsto (fun n => ∫ ω in s, (D a n ω).toReal ∂μ) atTop (𝓝 (∫ ω in s, Z ω ∂μ))) :
    (fun ω => (lowerMass a t ω).toReal) =ᵐ[μ] μ[Z | lowerFiltration t] := by
  have hm := measurable_lowerMass a t
  have hm₀ := hm.mono (lowerFiltration.le t) le_rfl
  have hfin : (∫⁻ ω, lowerMass a t ω ∂μ) ≠ ⊤ := by
    rw [← setLIntegral_univ, ← Set.preimage_univ (f := observe t),
      setLIntegral_lowerMass_limit a t ha hZ hZpos hlim _ MeasurableSet.univ, Set.preimage_univ,
      setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal hZ hZpos]
    exact ENNReal.ofReal_ne_top
  have hi := integrable_toReal_of_lintegral_ne_top hm₀.aemeasurable hfin
  refine ae_eq_condExp_of_forall_setIntegral_eq (lowerFiltration.le t) hZ
    (fun _ _ _ => hi.integrableOn) (fun S hS _ => ?_)
    hm.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨A, hA, rfl⟩ := hS
  rw [integral_toReal hm₀.aemeasurable (ae_restrict_of_ae (ae_lt_top hm₀ hfin)),
    setLIntegral_lowerMass_limit a t ha hZ hZpos hlim A hA,
    ← ofReal_integral_eq_lintegral_ofReal hZ.integrableOn (ae_restrict_of_ae hZpos),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hZpos))]

end CriticalBinaryStoppedLine

private theorem present_take_stopped {T : Tree} {u : Address}
    (hu : Present T u) (k : ℕ) : Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
      cases u with
      | nil => simp
      | cons j u =>
          change Present T (j :: u.take k)
          rw [present_cons] at hu ⊢
          exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

/-- The affine renewal weight with a strict upper barrier, in the original spatial units. -/
private def stoppedBarrierWeight (a : ℝ) (ω : ReproductionField) (u : Address) : ℝ :=
  if ∀ k ≤ u.length, position 0 ω (u.take k) < a then
    (1 + c * (a - position 0 ω u)) * Real.exp (ρ * position 0 ω u)
  else 0

private theorem stoppedBarrierWeight_of_cap (a : ℝ) (ω : ReproductionField)
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    {u : Address} (hu : Present (tree ω) u) :
    stoppedBarrierWeight a ω u =
      (1 + c * a) * Real.exp (ρ * position 0 ω u) -
        c * (position 0 ω u * Real.exp (ρ * position 0 ω u)) := by
  rw [stoppedBarrierWeight, ite_eq_left (fun k _ => hcap _ (present_take_stopped hu k))]
  ring

private theorem stoppedBarrier_generation_limit (a : ℝ) (ω : ReproductionField)
    (hcap : ∀ u, Present (tree ω) u → position 0 ω u < a)
    (hW : Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      Real.exp (ρ * position 0 ω u)) atTop (𝓝 0))
    (hD : Tendsto (fun n => criticalDerivativeMartingale n ω) atTop
      (𝓝 (criticalDerivativeMartingaleLimit ω))) :
    Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight a ω u)
      atTop (𝓝 (c * criticalDerivativeMartingaleLimit ω)) := by
  have hlim := (hW.const_mul (1 + c * a)).add (hD.const_mul c)
  rw [mul_zero, zero_add] at hlim
  refine hlim.congr fun n => ?_
  unfold criticalDerivativeMartingale
  rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u hu =>
    (stoppedBarrierWeight_of_cap a ω hcap (((mem_generation _ _ _).mp hu).1)).symm

private theorem tendsto_stoppedDerivative_of_barrier
    (line : ℝ → ReproductionField → Set Address)
    (hline : ∀ t ω u, u ∈ line t ω → Present (tree ω) u ∧ position 0 ω u < -t)
    (hbarrier : ∀ a : ℕ, 0 < a → ∀ᵐ ω ∂μ, ∃ Y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight a ω u)
        atTop (𝓝 Y) ∧
      Tendsto (fun t : ℝ => ∑' u, (line t ω).indicator (stoppedBarrierWeight a ω) u)
        atTop (𝓝 Y))
    (hfinite : ∀ᵐ ω ∂μ, ∀ t, (line t ω).Finite) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => -(∑' u, (line t ω).indicator
      (fun u => position 0 ω u * Real.exp (ρ * position 0 ω u)) u))
      atTop (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  classical
  have hc : 0 < c := by
    have hr : 0 < criticalBinaryRate := sharedShiftCriticalRate_pos (by norm_num)
    linarith
  have hbar (a : ℕ) : ∀ᵐ ω ∂μ, 0 < a → ∃ Y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight a ω u)
        atTop (𝓝 Y) ∧
      Tendsto (fun t : ℝ => ∑' u, (line t ω).indicator (stoppedBarrierWeight a ω) u)
        atTop (𝓝 Y) := by
    by_cases ha : 0 < a
    · simpa only [ha, true_implies] using hbarrier a ha
    · simp only [ha, false_implies, eventually_true]
  have hall := ae_all_iff.mpr hbar
  filter_upwards [hall, hfinite, CriticalBinaryDerivativeMartingale.tilted_additive_zero_and_upper_bound,
    ae_tendsto_criticalDerivativeMartingale] with ω hbar hfin hgen hD
  obtain ⟨b, hb⟩ := hgen.2
  let a : ℕ := b + 1
  have ha : 0 < a := Nat.succ_pos _
  have hcap u (hu : Present (tree ω) u) : position 0 ω u < (a : ℝ) := by
    exact (hb u hu).trans_lt (by dsimp [a]; exact_mod_cast Nat.lt_succ_self b)
  obtain ⟨Y, hYgen, hYline⟩ := hbar a ha
  have hY : Y = c * criticalDerivativeMartingaleLimit ω :=
    tendsto_nhds_unique hYgen (stoppedBarrier_generation_limit a ω hcap hgen.1 hD)
  let s (t : ℝ) := (hfin t).toFinset
  let W (t : ℝ) := ∑ u ∈ s t, Real.exp (ρ * position 0 ω u)
  let D (t : ℝ) := -(∑ u ∈ s t, position 0 ω u * Real.exp (ρ * position 0 ω u))
  let H (t : ℝ) := ∑ u ∈ s t, stoppedBarrierWeight a ω u
  have hsum (t : ℝ) (f : Address → ℝ) :
      (∑' u, (line t ω).indicator f u) = ∑ u ∈ s t, f u := by
    rw [tsum_eq_sum (s := s t)]
    · exact Finset.sum_congr rfl fun u hu =>
        Set.indicator_of_mem ((hfin t).mem_toFinset.mp hu) _
    · exact fun u hu => Set.indicator_of_notMem (fun hm => hu ((hfin t).mem_toFinset.mpr hm)) _
  have hH : Tendsto H atTop (𝓝 (c * criticalDerivativeMartingaleLimit ω)) := by
    simpa only [hsum, ← hY, H] using hYline
  have hsplit (t : ℝ) : H t = (1 + c * a) * W t + c * D t := by
    dsimp only [H, W, D]
    rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u hu =>
      stoppedBarrierWeight_of_cap a ω hcap (hline t ω u ((hfin t).mem_toFinset.mp hu)).1
  have hW : Tendsto W atTop (𝓝 0) := by
    have hsmall : Tendsto (fun t : ℝ => (c * t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hc)
    apply squeeze_zero' (Eventually.of_forall fun t =>
      Finset.sum_nonneg fun u _ => (Real.exp_pos _).le)
      ?_ (by simpa only [mul_zero] using hH.mul hsmall)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hct : 0 < c * t := mul_pos hc (zero_lt_one.trans_le ht)
    rw [← div_eq_mul_inv, le_div_iff₀ hct, mul_comm, hsplit]
    have hDge : t * W t ≤ D t := by
      dsimp only [W, D]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro u hu
      have hu' := (hline t ω u ((hfin t).mem_toFinset.mp hu)).2
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hWnonneg : 0 ≤ W t := Finset.sum_nonneg fun u _ => (Real.exp_pos _).le
    have ha' : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
    calc
      c * t * W t = c * (t * W t) := mul_assoc _ _ _
      _ ≤ c * D t := mul_le_mul_of_nonneg_left hDge hc.le
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity) hWnonneg)
  have hlim := (hH.sub (hW.const_mul (1 + c * a))).div_const c
  rw [mul_zero, sub_zero, mul_div_cancel_left₀ _ hc.ne'] at hlim
  refine hlim.congr fun t => ?_
  rw [hsum, hsplit, add_sub_cancel_left, mul_div_cancel_left₀ _ hc.ne']

private theorem CriticalBinaryStoppedLine.exists_barrier_generation_limit {a : ℝ} (ha : 0 < a) :
    ∃ Y : ReproductionField → ℝ, Integrable Y μ ∧
      StronglyMeasurable[⨆ n : ℕ, criticalGenerationMeasurableSpace n] Y ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight a ω u) atTop (𝓝 (Y ω)) := by
  obtain ⟨Q, hQ, hden⟩ := criticalBinaryDerivative_upperDensity_law ha
  let _ := hQ
  let d : ℕ → ReproductionField → ℝ := fun n ω => (criticalBinaryDerivativeUpperDensity a n ω).toReal
  let F := criticalBinaryDerivativeGenerationFiltration
  have hM : Martingale d F μ :=
    criticalBinaryDerivative_density_martingale (criticalBinaryDerivative_measurable_upperDensity a) hden
  have hb (n : ℕ) : eLpNorm (d n) 1 μ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hM.integrable n).1]
    calc
      _ ≤ ∫⁻ ω, criticalBinaryDerivativeUpperDensity a n ω ∂μ := by
        apply lintegral_mono
        intro ω
        change ‖(criticalBinaryDerivativeUpperDensity a n ω).toReal‖ₑ ≤ criticalBinaryDerivativeUpperDensity a n ω
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      _ = 1 := criticalBinaryDerivative_density_lintegral (criticalBinaryDerivative_measurable_upperDensity a) hden n
  let y := F.limitProcess d μ
  have hy : Integrable y μ := (hM.submartingale.memLp_limitProcess hb).integrable le_rfl
  have hym : StronglyMeasurable[⨆ n : ℕ, F n] y := Filtration.stronglyMeasurable_limitProcess
  let R := criticalBinaryDerivativeBarrierRenewal a
  have hR : 0 < R := criticalBinaryDerivative_barrierRenewal_pos ha.le
  refine ⟨fun ω => R * y ω, hy.const_mul _, hym.const_mul _, ?_⟩
  filter_upwards [hM.submartingale.ae_tendsto_limitProcess hb] with ω hω
  refine (hω.const_mul R).congr fun n => ?_
  change R * (criticalBinaryDerivativeUpperDensity a n ω).toReal = _
  rw [criticalBinaryDerivative_upperDensity_eq ha, ENNReal.toReal_ofReal
    (div_nonneg (criticalBinaryDerivative_upperTruncated_nonneg a n ω) hR.le),
    ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
  rfl


private theorem CriticalBinaryStoppedLine.barrier_common_limit_of_condExp (a : ℝ)
    {Y : ReproductionField → ℝ}
    (hY : Integrable Y μ)
    (hYm : StronglyMeasurable[⨆ n : ℕ, criticalGenerationMeasurableSpace n] Y)
    (hgen : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
      stoppedBarrierWeight a ω u) atTop (𝓝 (Y ω)))
    (hline : ∀ q : ℚ, (fun ω => ∑' u, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
      (stoppedBarrierWeight a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q])
    (hfinite : ∀ᵐ ω ∂μ, ∀ t, (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    ∀ᵐ ω ∂μ, ∃ y : ℝ,
      Tendsto (fun n => ∑ u ∈ generation (tree ω) n, stoppedBarrierWeight a ω u)
        atTop (𝓝 y) ∧
      Tendsto (fun t : ℝ => ∑' u, (CriticalBinaryStoppedLine.lowerLine t ω).indicator (stoppedBarrierWeight a ω) u)
        atTop (𝓝 y) := by
  let F : Filtration ℚ (inferInstance : MeasurableSpace ReproductionField) :=
    ⟨fun q => CriticalBinaryStoppedLine.lowerFiltration q,
      fun i j hij => CriticalBinaryStoppedLine.lowerFiltration.mono (by exact_mod_cast hij),
      fun q => CriticalBinaryStoppedLine.lowerFiltration.le _⟩
  have hm : StronglyMeasurable[⨆ n : ℕ, F (n : ℚ)] Y := by
    apply hYm.mono
    refine iSup_le fun n => ?_
    simpa only [F, Rat.cast_natCast] using CriticalBinaryStoppedLine.generation_le_iSup_lowerFiltration n
  have hrat := CriticalBinaryStoppedLine.ae_tendsto_rat_condExp F hY hm
  filter_upwards [hrat, ae_all_iff.mpr hline, hgen, hfinite] with ω hrat hline hgen hfinite
  refine ⟨Y ω, hgen, CriticalBinaryStoppedLine.tendsto_lowerLine_sum_of_rat ω _ hfinite ?_⟩
  exact hrat.congr fun q => (hline q).symm

private theorem stoppedBarrierWeight_eq_scaled_vertex {a : ℝ} (ha : 0 < a)
    (ω : ReproductionField) (u : Address) (hu : Present (tree ω) u) :
    stoppedBarrierWeight a ω u =
      criticalBinaryDerivativeBarrierRenewal a * (criticalBinaryDerivativeUpperVertex a u.length ω u).toReal := by
  simp only [stoppedBarrierWeight, criticalBinaryDerivativeUpperVertex, criticalTiltedVertexWeight, hu,
    and_self, ite_true, sub_zero]
  split
  · rename_i h
    have hgap : 0 < a - position 0 ω u :=
      sub_pos.mpr (by simpa only [List.take_length] using h u.length le_rfl)
    have hR := criticalBinaryDerivative_barrierRenewal_pos ha.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (div_nonneg (criticalBinaryDerivative_barrierRenewal_pos hgap.le).le hR.le)]
    change criticalBinaryDerivativeBarrierRenewal (a - position 0 ω u) * Real.exp (ρ * position 0 ω u) = _
    field_simp [hR.ne']
  · simp

private theorem stoppedBarrierSum_eq_scaled_lowerMass {a : ℝ} (ha : 0 < a) (t : ℝ)
    (ω : ReproductionField) (hf : (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    (∑' u : Address, (CriticalBinaryStoppedLine.lowerLine t ω).indicator (stoppedBarrierWeight a ω) u) =
      criticalBinaryDerivativeBarrierRenewal a * (CriticalBinaryStoppedLine.lowerMass a t ω).toReal := by
  classical
  let s := hf.toFinset
  have hmem (u : Address) : u ∈ s ↔ u ∈ CriticalBinaryStoppedLine.lowerLine t ω := hf.mem_toFinset
  have hsum {E : Type} [AddCommMonoid E] [TopologicalSpace E] (f : Address → E) :
      (∑' u : Address, (CriticalBinaryStoppedLine.lowerLine t ω).indicator f u) = ∑ u ∈ s, f u := by
    rw [tsum_eq_sum (s := s)]
    · exact Finset.sum_congr rfl fun u hu => Set.indicator_of_mem ((hmem u).mp hu) _
    · intro u hu
      exact Set.indicator_of_notMem (mt (hmem u).mpr hu) _
  rw [CriticalBinaryStoppedLine.lowerMass, hsum (stoppedBarrierWeight a ω),
    hsum (fun u => criticalBinaryDerivativeUpperVertex a u.length ω u), ENNReal.toReal_sum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun u hu =>
      stoppedBarrierWeight_eq_scaled_vertex ha ω u ((hmem u).mp hu).1
  · intro u _
    unfold criticalBinaryDerivativeUpperVertex criticalTiltedVertexWeight
    exact ENNReal.mul_ne_top (by split <;> simp) (by split <;> simp)

private theorem CriticalBinaryStoppedLine.stoppedBarrier_project (a : ℝ) (Y : ReproductionField → ℝ)
    (ha : 0 < a) (hY : Integrable Y μ)
    (hgen : ∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight a ω u) atTop (𝓝 (Y ω)))
    (q : ℚ) (hfinite : ∀ᵐ ω ∂μ, (CriticalBinaryStoppedLine.lowerLine q ω).Finite) :
    (fun ω => ∑' u : Address, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
      (stoppedBarrierWeight a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q] := by
  obtain ⟨Q, hQ, hden⟩ := criticalBinaryDerivative_upperDensity_law ha
  let _ := hQ
  let d : ℕ → ReproductionField → ℝ := fun n ω => (criticalBinaryDerivativeUpperDensity a n ω).toReal
  let Z := criticalBinaryDerivativeGenerationFiltration.limitProcess d μ
  let R := criticalBinaryDerivativeBarrierRenewal a
  have hR : 0 < R := criticalBinaryDerivative_barrierRenewal_pos ha.le
  have hM : Martingale d criticalBinaryDerivativeGenerationFiltration μ :=
    criticalBinaryDerivative_density_martingale (criticalBinaryDerivative_measurable_upperDensity a) hden
  have hui := criticalBinaryDerivative_upperDensity_uniformIntegrable ha
  have hlim := hM.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hui
  have hZpos : 0 ≤ᵐ[μ] Z := by
    filter_upwards [hlim] with ω hω
    change 0 ≤ Z ω
    exact ge_of_tendsto' hω fun _ => ENNReal.toReal_nonneg
  have heq : (fun ω => R * Z ω) =ᵐ[μ] Y := by
    filter_upwards [hlim, hgen] with ω hω hYω
    refine tendsto_nhds_unique ((hω.const_mul R).congr fun n => ?_) hYω
    change R * (criticalBinaryDerivativeUpperDensity a n ω).toReal = _
    rw [criticalBinaryDerivative_upperDensity_eq ha, ENNReal.toReal_ofReal
      (div_nonneg (criticalBinaryDerivative_upperTruncated_nonneg a n ω) hR.le),
      ← mul_div_assoc, mul_div_cancel_left₀ _ hR.ne']
    rfl
  have hZi : Integrable Z μ := (hY.const_mul R⁻¹).congr (by
    filter_upwards [heq] with ω hω
    change R⁻¹ * Y ω = Z ω
    rw [← hω, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul])
  have hnorm := hM.submartingale.tendsto_eLpNorm_one_limitProcess hui
  have hset (s : Set ReproductionField) :
      Tendsto (fun n => ∫ ω in s, d n ω ∂μ) atTop (𝓝 (∫ ω in s, Z ω ∂μ)) := by
    apply tendsto_setIntegral_of_L1 Z hZi.1 (Eventually.of_forall hM.integrable) _ s
    refine hnorm.congr fun n => ?_
    exact eLpNorm_one_eq_lintegral_enorm ((hM.integrable n).1.sub hZi.1)
  have hp := CriticalBinaryStoppedLine.lowerMass_toReal_eq_condExp a (q : ℝ) ha hZi hZpos hset
  apply EventuallyEq.trans _ (condExp_congr_ae heq)
  have hsmul : μ[R • Z | CriticalBinaryStoppedLine.lowerFiltration q] =ᵐ[μ] R • μ[Z | CriticalBinaryStoppedLine.lowerFiltration q] :=
    condExp_smul R Z _
  apply EventuallyEq.trans _ hsmul.symm
  filter_upwards [hfinite, hp] with ω hf hp
  change _ = R * μ[Z | CriticalBinaryStoppedLine.lowerFiltration q] ω
  rw [stoppedBarrierSum_eq_scaled_lowerMass ha _ ω hf, hp]

private theorem CriticalBinaryStoppedLine.stoppedDerivative_of_optional_projection
    (hproject : ∀ (a : ℝ) (Y : ReproductionField → ℝ),
      0 < a → Integrable Y μ →
      (∀ᵐ ω ∂μ, Tendsto (fun n => ∑ u ∈ generation (tree ω) n,
        stoppedBarrierWeight a ω u) atTop (𝓝 (Y ω))) →
      ∀ q : ℚ, (fun ω => ∑' u : Address, (CriticalBinaryStoppedLine.lowerLine q ω).indicator
        (stoppedBarrierWeight a ω) u) =ᵐ[μ] μ[Y | CriticalBinaryStoppedLine.lowerFiltration q])
    (hfinite : ∀ᵐ ω ∂μ, ∀ t : ℝ, (CriticalBinaryStoppedLine.lowerLine t ω).Finite) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => -(∑' u, (CriticalBinaryStoppedLine.lowerLine t ω).indicator
      (fun u => position 0 ω u * Real.exp (ρ * position 0 ω u)) u))
      atTop (𝓝 (criticalDerivativeMartingaleLimit ω)) := by
  refine tendsto_stoppedDerivative_of_barrier CriticalBinaryStoppedLine.lowerLine ?_ ?_ hfinite
  · exact fun _ _ _ hu => ⟨hu.1, hu.2.2⟩
  · intro a ha
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    obtain ⟨Y, hY, hYm, hgen⟩ := CriticalBinaryStoppedLine.exists_barrier_generation_limit ha'
    exact CriticalBinaryStoppedLine.barrier_common_limit_of_condExp a hY hYm hgen
      (hproject a Y ha' hY hgen) hfinite

end BGW.BranchingRandomWalk
