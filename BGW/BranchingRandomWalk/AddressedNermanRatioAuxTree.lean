/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxAbstract
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxExploration
public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Data.List.GetD
import BGW.Probability.ExponentialRace
public import BGW.BranchingRandomWalk.AddressedNermanRatioAuxMeasurable

/-!
# Readdressing a tree by ordered child lists
-/

public section

noncomputable section

open BGW.LocallyFinite
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

/-- A one-step extension is present exactly when its parent and child index are present. -/
theorem present_snoc (T : Tree) (u : Address) (j : ℕ) :
    Present T (u ++ [j]) ↔ Present T u ∧ 1 ≤ j ∧ j ≤ T.val u := by
  induction u generalizing T with
  | nil => simp [present_cons, degree]
  | cons i u ih =>
    simp only [List.cons_append, present_cons, ih (child T i), child_offspring]
    tauto

/-- The position at a one-step extension is obtained by adding its last displacement. -/
theorem position_snoc (x : ℝ) (ω : ReproductionField) (u : Address) (j : ℕ) :
    position x ω (u ++ [j]) = position x ω u + (ω u).2 (j - 1) := by
  induction u generalizing x ω with
  | nil => simp [position]
  | cons i u ih =>
    simp only [List.cons_append, position_cons]
    rw [ih]
    rfl

/-- Present vertices have their unpruned litter sizes. -/
theorem count_eq_degree (ω : ReproductionField) {u : Address} (hu : Present (tree ω) u) :
    (tree ω).val u = (ω u).1 := by
  induction u generalizing ω with
  | nil => rfl
  | cons j u ih =>
    have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨hu.1, by simpa only [degree_tree] using hu.2.1⟩
    rw [← child_offspring, child_tree_eq ω hj]
    exact ih _ (by simpa only [← child_tree_eq ω hj] using hu.2.2)

/-- The canonical fold extends the represented address at each new child step. Valid labels
are positive. If `j - 1` is outside the current child list, that step contributes `[]`; truncated
subtraction also makes label zero select the same index as label one. -/
@[expose] def address (children : Address → List Address) (u : Address) : Address :=
  u.foldl (fun a j => (children a).getD (j - 1) []) []

/-- A valid one-step extension has an in-range index in the represented child's list. -/
theorem present_snoc_iff_index (children : Address → List Address) (f : ReproductionField)
    (hcount : ∀ u, (f u).1 = (children (address children u)).length)
    (u : Address) (j : ℕ) :
    Present (tree f) (u ++ [j]) ↔
      Present (tree f) u ∧ 1 ≤ j ∧ j - 1 < (children (address children u)).length := by
  rw [present_snoc]
  constructor
  · rintro ⟨hu, hj, hb⟩
    rw [count_eq_degree f hu, hcount] at hb
    exact ⟨hu, hj, by omega⟩
  · rintro ⟨hu, hj, hb⟩
    refine ⟨hu, hj, ?_⟩
    rw [count_eq_degree f hu, hcount]
    omega

/-- At a vertex of the represented tree, successive position differences telescope. -/
theorem position_eq_address_value (children : Address → List Address)
    (value : Address → ℝ) (hroot : value [] = 0) (u : Address)
    (hu : Present (tree (fun v => ofActive (children (address children v)).length
      (fun j => value ((children (address children v)).get j) - value (address children v)))) u) :
    position 0 (fun v => ofActive (children (address children v)).length
      (fun j => value ((children (address children v)).get j) - value (address children v))) u =
        value (address children u) := by
  let f : ReproductionField := fun v => ofActive (children (address children v)).length
    (fun j => value ((children (address children v)).get j) - value (address children v))
  change Present (tree f) u at hu
  change position 0 f u = value (address children u)
  induction u using List.reverseRecOn with
  | nil => simpa [address] using hroot.symm
  | append_singleton u j ih =>
    obtain ⟨hp, _, hb⟩ := (present_snoc_iff_index children f (fun _ => rfl) u j).mp hu
    rw [position_snoc, ih hp]
    have ha : address children (u ++ [j]) =
        (children (address children u)).getD (j - 1) [] := by simp [address]
    rw [ha, List.getD_eq_getElem _ _ hb]
    change value (address children u) +
      (ofActive (children (address children u)).length (fun i =>
        value ((children (address children u)).get i) - value (address children u))).2
          (j - 1) = _
    rw [ofActive_displacement_of_lt _ _ hb]
    simp only [List.get_eq_getElem]
    ring

/-- Equal trees and equal birth times at present vertices give equal total birth counts. -/
theorem totalBirths_congr {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    {x y : Ω} (ht : M.tree x = M.tree y)
    (hb : ∀ u, Present (M.tree x) u → M.birthTime x u = M.birthTime y u) (t : ℝ) :
    M.totalBirths t x = M.totalBirths t y := by
  classical
  rw [M.totalBirths_eq, M.totalBirths_eq]
  apply tsum_congr
  intro u
  by_cases hu : Present (M.tree x) u
  · simp [Set.indicator, ← ht, hu, hb u hu]
  · simp [Set.indicator, ← ht, hu]

/-- A characteristic sum is determined by the data at its present vertices. -/
theorem characteristicSum_congr {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (χ : AddressedReproduction.Characteristic Ω) {x y : Ω} (ht : M.tree x = M.tree y)
    (hb : ∀ u, Present (M.tree x) u → M.birthTime x u = M.birthTime y u)
    (hc : ∀ u, Present (M.tree x) u → χ x u = χ y u) (t : ℝ) :
    M.characteristicSum χ t x = M.characteristicSum χ t y := by
  classical
  rw [M.characteristicSum_eq, M.characteristicSum_eq]
  apply tsum_congr
  intro u
  by_cases hu : Present (M.tree x) u
  · simp [← ht, hu, hb u hu, hc u hu]
  · simp [← ht, hu]

private theorem address_snoc (children : Address → List Address) (u : Address) (j : ℕ) :
    address children (u ++ [j]) = (children (address children u)).getD (j - 1) [] := by
  simp [address]

/-- Child lists for a relation with unique parents give a bijection onto the rooted tree. -/
theorem address_bijOn (children : Address → List Address) (R : Address → Address → Prop)
    (f : ReproductionField) (hcount : ∀ u, (f u).1 = (children (address children u)).length)
    (hroot : ∀ u, ¬ R u [])
    (hmem : ∀ u v, v ∈ children u → R u v)
    (hnodup : ∀ u, (children u).Nodup)
    (henum : ∀ u ∈ ⋃ n : ℕ, Nat.rec ({[]} : Set Address)
        (fun _ prev => {v | ∃ w ∈ prev, R w v}) n,
      ∀ v, R u v → v ∈ children u)
    (hparent : ∀ {u v w}, u ∈ (⋃ n : ℕ, Nat.rec ({[]} : Set Address)
        (fun _ prev => {v | ∃ a ∈ prev, R a v}) n) →
      v ∈ (⋃ n : ℕ, Nat.rec ({[]} : Set Address)
        (fun _ prev => {v | ∃ a ∈ prev, R a v}) n) → R u w → R v w → u = v) :
    Set.BijOn (address children) {u | Present (tree f) u}
      (⋃ n : ℕ, Nat.rec ({[]} : Set Address)
        (fun _ prev => {v | ∃ w ∈ prev, R w v}) n) := by
  let gen : ℕ → Set Address := fun n => Nat.rec {[]}
    (fun _ prev => {v | ∃ w ∈ prev, R w v}) n
  have hEdge {u : Address} {j : ℕ} (h : Present (tree f) (u ++ [j])) :
      R (address children u) (address children (u ++ [j])) := by
    obtain ⟨_, _, hb⟩ := (present_snoc_iff_index children f hcount u j).mp h
    rw [address_snoc, List.getD_eq_getElem _ _ hb]
    exact hmem _ _ (List.getElem_mem hb)
  have hmap : ∀ {u}, Present (tree f) u → address children u ∈ gen u.length := by
    intro u hu
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u j ih =>
        have hp := ((present_snoc_iff_index children f hcount u j).mp hu).1
        simpa only [List.length_append, List.length_singleton] using
          (show address children (u ++ [j]) ∈ gen (u.length + 1) from
            ⟨address children u, ih hp, hEdge hu⟩)
  have hinj : ∀ {u v}, Present (tree f) u → Present (tree f) v →
        address children u = address children v → u = v := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro v _ hv he
        obtain rfl | ⟨v, j, rfl⟩ := by
          simpa only [List.concat_eq_append] using v.eq_nil_or_concat
        · rfl
        · exact (hroot _ (he.symm ▸ hEdge hv)).elim
    | append_singleton u i ih =>
        intro v hu hv he
        obtain rfl | ⟨v, j, rfl⟩ := by
          simpa only [List.concat_eq_append] using v.eq_nil_or_concat
        · exact (hroot _ (he ▸ hEdge hu)).elim
        · obtain ⟨hpu, hi, hbi⟩ := (present_snoc_iff_index children f hcount u i).mp hu
          obtain ⟨hpv, hj, hbj⟩ := (present_snoc_iff_index children f hcount v j).mp hv
          have hp := hparent (Set.mem_iUnion.mpr ⟨u.length, hmap hpu⟩)
            (Set.mem_iUnion.mpr ⟨v.length, hmap hpv⟩) (he ▸ hEdge hu) (hEdge hv)
          have huv := ih hpu hpv hp
          subst v
          rw [address_snoc, address_snoc, List.getD_eq_getElem _ _ hbi,
            List.getD_eq_getElem _ _ hbj] at he
          have hij := (List.Nodup.getElem_inj_iff (hnodup _) (hi := hbi) (hj := hbj)).mp he
          obtain rfl : i = j := by omega
          rfl
  have hsurj : ∀ n, ∀ {v}, v ∈ gen n →
      ∃ u, Present (tree f) u ∧ address children u = v := by
    intro n
    induction n with
    | zero =>
        intro v hv
        have hv' : v = [] := hv
        subst v
        exact ⟨[], present_nil _, rfl⟩
    | succ n ih =>
        intro v hv
        obtain ⟨w, hw, hR⟩ := hv
        obtain ⟨u, hu, rfl⟩ := ih hw
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp
          (henum (address children u) (Set.mem_iUnion.mpr ⟨n, hw⟩) v hR)
        have hsub : i + 1 - 1 = i := by omega
        refine ⟨u ++ [i + 1], (present_snoc_iff_index children f hcount u (i + 1)).mpr
          ⟨hu, by omega, hsub.symm ▸ hi⟩, ?_⟩
        rw [address_snoc, hsub, List.getD_eq_getElem _ _ hi, he]
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact Set.mem_iUnion.mpr ⟨u.length, hmap hu⟩
  · intro u hu v hv h
    exact hinj hu hv h
  · intro v hv
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact hsurj n hn

/-- A strict record relative to a strict-record parent is itself a strict record. -/
theorem strictRecord_of_exit (z : Address → ℝ) {u v : Address}
    (hu : u <+: v)
    (hrecord : ∀ k < u.length, z u < z (u.take k))
    (hbetween : ∀ k, u.length ≤ k → k < v.length → z u ≤ z (v.take k))
    (hbelow : z v < z u) :
    ∀ k < v.length, z v < z (v.take k) := by
  intro k hk
  by_cases h : k < u.length
  · have ht : u.take k = v.take k := by
      rw [List.prefix_iff_eq_take.mp hu, List.take_take, min_eq_left h.le]
    rw [← ht]
    exact hbelow.trans (hrecord k h)
  · exact hbelow.trans_le (hbetween k (Nat.le_of_not_gt h) hk)

/-- Two strict record candidate parents of the same first exit coincide. -/
theorem strictRecord_parent_unique (z : Address → ℝ) {u v w : Address}
    (hu : u <+: w) (hv : v <+: w) (hul : u.length < w.length) (hvl : v.length < w.length)
    (hru : ∀ k < u.length, z u < z (u.take k))
    (hrv : ∀ k < v.length, z v < z (v.take k))
    (huge : ∀ k, u.length ≤ k → k < w.length → z u ≤ z (w.take k))
    (hvge : ∀ k, v.length ≤ k → k < w.length → z v ≤ z (w.take k)) : u = v := by
  have hu' := List.prefix_iff_eq_take.mp hu
  have hv' := List.prefix_iff_eq_take.mp hv
  rcases lt_trichotomy u.length v.length with h | h | h
  · have hle := huge v.length h.le hvl
    have hlt := hrv u.length h
    rw [← hv'] at hle
    rw [hv', List.take_take, min_eq_left h.le, ← hu', ← hv'] at hlt
    exact (not_lt_of_ge hle hlt).elim
  · rw [hu', hv', h]
  · have hle := hvge u.length h.le hul
    have hlt := hru v.length h
    rw [← hu'] at hle
    rw [hu', List.take_take, min_eq_left h.le, ← hv', ← hu'] at hlt
    exact (not_lt_of_ge hle hlt).elim

/-- Each original-field coordinate below a fixed prefix has the original product law. -/
theorem map_descendantField (a : Address) :
    (fieldLaw sharedShiftCriticalBinaryLaw).map (fun ω => criticalDescendantField ω a) =
      fieldLaw sharedShiftCriticalBinaryLaw := by
  have he : (fun ω => criticalDescendantField ω a) = fun ω v => ω (a ++ v) := by
    funext ω v
    exact criticalDescendantField_apply ω a v
  rw [he]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Address => sharedShiftCriticalBinaryLaw)
    (f := fun v : Address => a ++ v) (fun _ _ h => List.append_cancel_left h)

private theorem present_descendant (ω : ReproductionField) (u v : Address)
    (h : Present (tree ω) (u ++ v)) : Present (tree (criticalDescendantField ω u)) v := by
  induction u generalizing ω with
  | nil => exact h
  | cons j u ih =>
    have hj : 1 ≤ j ∧ j ≤ (ω []).1 := ⟨h.1, by simpa only [degree_tree] using h.2.1⟩
    rw [criticalDescendantField_cons]
    apply ih
    rw [← child_tree_eq ω hj]
    exact h.2.2

private theorem position_descendant (x : ℝ) (ω : ReproductionField) (u v : Address) :
    position x ω (u ++ v) = position (position x ω u) (criticalDescendantField ω u) v := by
  induction u generalizing x ω with
  | nil => rfl
  | cons j u ih =>
    simp only [List.cons_append, position_cons, criticalDescendantField_cons]
    exact ih _ _

/-- A strict lower exit below a prefix lies in the shifted zero-start stopped line. -/
theorem strictExit_mem_descendantLine (ω : ReproductionField) {u w : Address}
    (huw : u <+: w) (hlen : u.length < w.length) (hp : Present (tree ω) w)
    (hbetween : ∀ k, u.length ≤ k → k < w.length →
      position 0 ω u ≤ position 0 ω (w.take k))
    (hbelow : position 0 ω w < position 0 ω u) :
    w ∈ (u ++ ·) '' criticalStoppedLine 0 (criticalDescendantField ω u) := by
  obtain ⟨v, rfl⟩ := huw
  refine ⟨v, ⟨present_descendant ω u v hp, ?_, ?_⟩, rfl⟩
  · intro k hk
    have h := hbetween (u.length + k) (by omega) (by simp; omega)
    have hidx : u.length + k - u.length = k := by omega
    rw [List.take_append, List.take_of_length_le (by omega), hidx, position_descendant] at h
    rw [position_eq_add_sum_increments (position 0 ω u)] at h
    rw [position_eq_add_sum_increments]
    linarith
  · rw [position_descendant, position_eq_add_sum_increments] at hbelow
    rw [position_eq_add_sum_increments]
    linarith

/-- All vertices reached by a strict-exit generation are strict records along their lineages. -/
theorem strictRecord_of_mem_ladder (ω : ReproductionField) (u : Address)
    (hu : u ∈ ⋃ n : ℕ, Nat.rec ({[]} : Set Address)
      (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n) :
    ∀ k < u.length, position 0 ω u < position 0 ω (u.take k) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
  clear hu
  induction n generalizing u with
  | zero =>
      have h : u = [] := hn
      simp [h]
  | succ n ih =>
      obtain ⟨a, ha, h⟩ := hn
      exact strictRecord_of_exit (position 0 ω) h.1 (ih a ha) h.2.2.2.1 h.2.2.2.2

/-- Finite local litters give a bijection from raw addresses to original strict-record vertices. -/
theorem ladderAddress_bijOn (ω : ReproductionField)
    (hfinite : ∀ u ∈ ⋃ n : ℕ, Nat.rec ({[]} : Set Address)
      (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n,
        (ladderChildren ω u).Finite) :
    Set.BijOn (address (ladderChildrenList ω))
      {u | Present (tree (fun v => ladderReproduction (address (ladderChildrenList ω) v) ω)) u}
      (⋃ n : ℕ, Nat.rec ({[]} : Set Address)
        (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n) := by
  classical
  apply address_bijOn (ladderChildrenList ω) (fun u v => v ∈ ladderChildren ω u)
  · intro u
    rfl
  · intro u h
    have := h.2.1
    simp at this
  · intro u v h
    by_cases hf : (ladderChildren ω u).Finite
    · simpa [ladderChildrenList, hf] using h
    · simp [ladderChildrenList, hf] at h
  · intro u
    by_cases hf : (ladderChildren ω u).Finite
    · simp [ladderChildrenList, hf]
    · simp [ladderChildrenList, hf]
  · intro u hu v hv
    simpa [ladderChildrenList, hfinite u hu] using hv
  · intro u v w hu hv huw hvw
    exact strictRecord_parent_unique (position 0 ω) huw.1 hvw.1 huw.2.1 hvw.2.1
      (strictRecord_of_mem_ladder ω u hu) (strictRecord_of_mem_ladder ω v hv)
      huw.2.2.2.1 hvw.2.2.2.1

/-- A generation enumeration satisfying the same recursion has the same readdressing. -/
theorem ladderAddress_bijOn_of_generation_eq (ω : ReproductionField) (g : ℕ → Set Address)
    (h0 : g 0 = {[]})
    (hs : ∀ n, g (n + 1) = {v | ∃ u ∈ g n, v ∈ ladderChildren ω u})
    (hfinite : ∀ u ∈ ⋃ n, g n, (ladderChildren ω u).Finite) :
    Set.BijOn (address (ladderChildrenList ω))
      {u | Present (tree (fun v => ladderReproduction (address (ladderChildrenList ω) v) ω)) u}
      (⋃ n, g n) := by
  have hg : g = fun n => Nat.rec ({[]} : Set Address)
      (fun _ prev => {v | ∃ a ∈ prev, v ∈ ladderChildren ω a}) n := by
    funext n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hs n, ih]
  rw [hg] at hfinite ⊢
  exact ladderAddress_bijOn ω hfinite

/-- The critical binary field has simultaneously finite strict lower-exit litters. -/
theorem ae_ladderChildren_finite :
    ∀ᵐ ω ∂fieldLaw sharedShiftCriticalBinaryLaw, ∀ u, (ladderChildren ω u).Finite := by
  rw [ae_all_iff]
  intro u
  have h := (ae_criticalStoppedLine_finite.mono fun ω hω => hω 0)
  rw [← map_descendantField u] at h
  have hm : Measurable (fun ω => criticalDescendantField ω u) := by
    apply Measurable.of_eval
    intro v
    simpa only [criticalDescendantField_apply] using measurable_pi_apply (u ++ v)
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with ω hω
  refine (hω.image (u ++ ·)).subset ?_
  intro w hw
  exact strictExit_mem_descendantLine ω hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2

private theorem measurable_rawBirths (t : ℝ) :
    Measurable (fun ω : ReproductionField =>
      ∑' u : Address, {v | Present (tree ω) v ∧ position 0 ω v ≤ t}.indicator
        (fun _ => (1 : ℝ≥0∞)) u) := by
  apply Measurable.tsum
  intro u
  classical
  simp only [Set.indicator, Set.mem_ofPred_eq]
  exact measurable_const.ite
    (((measurableSet_present u).preimage measurable_tree).inter
      (measurableSet_le (measurable_position 0 u) measurable_const))
    measurable_const

/-- Total births are measurable as a function of a measurable reproduction field. -/
theorem measurable_totalBirths {Ω : Type*} [MeasurableSpace Ω] (M : AddressedReproduction Ω)
    (hm : ∀ u, Measurable (M.reproduction u)) (t : ℝ) : Measurable (M.totalBirths t) := by
  change Measurable fun ω => M.totalBirths t ω
  simp only [M.totalBirths_eq, M.tree_eq, M.birthTime_eq]
  exact (measurable_rawBirths t).comp (Measurable.of_eval hm)

private theorem raw_births_le_weighted_sum (ω : ReproductionField) (t : ℝ) :
    (∑' u : Address, {v | Present (tree ω) v ∧ position 0 ω v ≤ t}.indicator
      (fun _ => (1 : ℝ≥0∞)) u) ≤ ENNReal.ofReal (Real.exp (2 * t)) *
      ∑' u : Address, {v | Present (tree ω) v}.indicator
        (fun v => ENNReal.ofReal (Real.exp (-2 * position 0 ω v))) u := by
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro u
  by_cases h : u ∈ {v | Present (tree ω) v ∧ position 0 ω v ≤ t}
  · have hp : u ∈ {v | Present (tree ω) v} := h.1
    rw [Set.indicator_of_mem h, Set.indicator_of_mem hp, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith [h.2]))
  · rw [Set.indicator_of_notMem h]
    exact zero_le

private theorem lintegral_weighted_births (L : Measure Reproduction) [IsProbabilityMeasure L] :
    (∫⁻ ω, ∑' u : Address, {v | Present (tree ω) v}.indicator
      (fun v => ENNReal.ofReal (Real.exp (-2 * position 0 ω v))) u ∂fieldLaw L) =
      ∑' n : ℕ, (∫⁻ s, ENNReal.ofReal (Real.exp (-2 * s)) ∂intensity L) ^ n := by
  let h := fun (n : ℕ) (u : Address) (ω : ReproductionField) =>
    {v | Present (tree ω) v ∧ v.length = n}.indicator
      (fun v => ENNReal.ofReal (Real.exp (-2 * position 0 ω v))) u
  have hm (n : ℕ) (u : Address) : Measurable (h n u) := by
    apply Measurable.indicator (f := fun ω : ReproductionField =>
      ENNReal.ofReal (Real.exp (-2 * position 0 ω u)))
    · exact (measurable_const.mul (measurable_position 0 u)).exp.ennreal_ofReal
    · exact ((measurableSet_present u).preimage measurable_tree).inter
        (MeasurableSet.const (u.length = n))
  have he (ω : ReproductionField) (n : ℕ) :
      (∑' u : Address, h n u ω) =
        (generation (tree ω) n).attach.sum (fun u =>
          ENNReal.ofReal (Real.exp (-2 * position 0 ω u.val))) := by
    have hs : {v | Present (tree ω) v ∧ v.length = n} =
        ↑(generation (tree ω) n) := by ext v; exact (mem_generation _ _ _).symm
    unfold h
    rw [hs, ← sum_eq_tsum_indicator]
    exact (Finset.sum_attach _ (fun u => ENNReal.ofReal (Real.exp (-2 * position 0 ω u)))).symm
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, ∑' u : Address, h n u ω ∂fieldLaw L := by
      apply lintegral_congr
      intro ω
      rw [← ENNReal.tsum_fiberwise
        (fun u : Address => {v | Present (tree ω) v}.indicator
          (fun v => ENNReal.ofReal (Real.exp (-2 * position 0 ω v))) u) List.length]
      apply tsum_congr
      intro n
      rw [tsum_subtype, Set.indicator_indicator]
      rw [show List.length ⁻¹' {n} ∩ {v : Address | Present (tree ω) v} =
        {v | Present (tree ω) v ∧ v.length = n} by ext v; simp [and_comm]]
    _ = ∑' n : ℕ, ∫⁻ ω, ∑' u : Address, h n u ω ∂fieldLaw L :=
      lintegral_tsum fun n => (Measurable.tsum (hm n)).aemeasurable
    _ = _ := by
      apply tsum_congr
      intro n
      simp_rw [he]
      simpa only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] using
        lintegral_sum_generation_exp L n 0 (-2)

/-- The addressed intensity equals the one-generation intensity of the root litter law. -/
theorem intensity_eq_of_root_litter {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (hm : Measurable (M.reproduction [])) (hint : M.HasReproductionIntensity) :
    intensity (M.law.map (M.reproduction [])) = M.intensity := by
  let _ : IsProbabilityMeasure (M.law.map (M.reproduction [])) :=
    Measure.isProbabilityMeasure_map_iff hm.aemeasurable |>.2 inferInstance
  ext A hA
  have hg : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, lintegral_intensity _ hg,
    lintegral_map (measurable_activeSum hg) hm, (hasReproductionIntensity_iff M).mp hint A hA]
  apply lintegral_congr
  intro ω
  simp only [AddressedReproduction.litterMeasure_eq, Measure.finsetSum_apply _ _ A,
    Measure.dirac_apply' _ hA, active]

/-- The mean of the birth count is bounded by the discounted geometric generation sum. -/
theorem lintegral_totalBirths_le {Ω : Type*} [MeasurableSpace Ω]
    (M : AddressedReproduction Ω) [IsProbabilityMeasure M.law]
    (hm : ∀ u, Measurable (M.reproduction u))
    (hind : iIndepFun M.reproduction M.law) (hint : M.HasReproductionIntensity)
    (hsame : ∀ u, M.law.map (M.reproduction u) = M.law.map (M.reproduction [])) (t : ℝ) :
    (∫⁻ ω, M.totalBirths t ω ∂M.law) ≤ ENNReal.ofReal (Real.exp (2 * t)) *
      ∑' n : ℕ, (∫⁻ s, ENNReal.ofReal (Real.exp (-2 * s)) ∂M.intensity) ^ n := by
  let L := M.law.map (M.reproduction [])
  let _ : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map_iff
    (hm []).aemeasurable |>.2 inferInstance
  have hfield : M.law.map (fun ω u => M.reproduction u ω) = fieldLaw L := by
    rw [iIndepFun.map_fun_eq_infinitePi_map hm hind]
    change _ = Measure.infinitePi _
    simp_rw [hsame]
    rfl
  have hi := intensity_eq_of_root_litter M (hm []) hint
  rw [← hi]
  simp_rw [M.totalBirths_eq, M.tree_eq, M.birthTime_eq]
  rw [← lintegral_map (measurable_rawBirths t) (Measurable.of_eval hm), hfield]
  refine (lintegral_mono fun ω => raw_births_le_weighted_sum ω t).trans_eq ?_
  rw [lintegral_const_mul, lintegral_weighted_births]
  apply Measurable.tsum
  intro u
  exact ((measurable_const.mul (measurable_position 0 u)).exp.ennreal_ofReal).indicator
    ((measurableSet_present u).preimage measurable_tree)

/-- The first root displacement is negative in a binary litter with positive probability. -/
theorem criticalBinary_root_negative_pos :
    0 < sharedShiftCriticalBinaryLaw {r : Reproduction | r.1 = 2 ∧ r.2 0 < 0} := by
  let lam := sharedShiftCriticalRate 2
  have hlam : 0 < lam := sharedShiftCriticalRate_pos (by norm_num)
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let Q := ((Measure.dirac (2 : ℕ)).prod (expMeasure (1 : ℝ))).prod
    (Measure.infinitePi fun _ : ℕ => expMeasure lam)
  let T : ((ℕ × ℝ) × (ℕ → ℝ)) → Reproduction :=
    fun p => (p.1.1, fun i => p.1.2 - p.2 i)
  let A : Set Reproduction := {r | r.1 = 2 ∧ r.2 0 < 0}
  let S : Set ((ℕ × ℝ) × (ℕ → ℝ)) :=
    (({2} : Set ℕ) ×ˢ Set.Iic 1) ×ˢ {y | 1 < y 0}
  have hT : Measurable T := by fun_prop
  have hA : MeasurableSet A := by
    exact ((measurableSet_singleton 2).preimage measurable_fst).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hsub : S ⊆ T ⁻¹' A := by
    rintro ⟨⟨n, E⟩, y⟩ ⟨⟨hn, hE⟩, hy⟩
    change n = 2 at hn
    change E ≤ 1 at hE
    change 1 < y 0 at hy
    change n = 2 ∧ E - y 0 < 0
    exact ⟨hn, by linarith⟩
  have hclock : expMeasure (1 : ℝ) (Set.Iic 1) =
      ENNReal.ofReal (1 - Real.exp (-1)) := by
    rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq zero_lt_one]
    norm_num
  have hpi : (Measure.infinitePi fun _ : ℕ => expMeasure lam) {y | 1 < y 0} =
      ENNReal.ofReal (Real.exp (-lam)) := by
    rw [show {y : ℕ → ℝ | 1 < y 0} = (fun y => y 0) ⁻¹' Set.Ioi 1 by ext; simp,
      ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      Measure.infinitePi_map_eval, BGW.Probability.expMeasure_Ioi_of_nonneg hlam zero_le_one]
    congr 2
    ring
  have hQS : Q S = ENNReal.ofReal (1 - Real.exp (-1)) *
      ENNReal.ofReal (Real.exp (-lam)) := by
    simp only [Q, S, Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton 2),
      Set.indicator_of_mem (Set.mem_singleton 2), Pi.one_apply, hclock, hpi, one_mul]
  have hSpos : 0 < Q S := by
    rw [hQS]
    exact ENNReal.mul_pos
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))).ne'
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  change 0 < (Q.map T) A
  rw [Measure.map_apply hT hA]
  exact lt_of_lt_of_le hSpos (measure_mono hsub)

/-- The event that the first root child is the singleton-target endpoint has positive mass. -/
theorem criticalBinary_single_root_line_event_pos :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let E := {ω : ReproductionField | ∀ _ : Unit, ([1] : Address) ∈ criticalStoppedLine 0 ω}
    0 < P E := by
  intro P E
  let A : Set Reproduction := {r | r.1 = 2 ∧ r.2 0 < 0}
  let B : Set ReproductionField := {ω | (ω []).1 = 2 ∧ (ω []).2 0 < 0}
  have hA : MeasurableSet A := by
    exact ((measurableSet_singleton 2).preimage measurable_fst).inter
      (measurableSet_lt ((measurable_pi_apply 0).comp measurable_snd) measurable_const)
  have hBpos : 0 < P B := by
    change 0 < P ((fun ω => ω []) ⁻¹' A)
    rw [← Measure.map_apply (measurable_pi_apply []) hA, fieldLaw_map_root]
    exact criticalBinary_root_negative_pos
  apply lt_of_lt_of_le hBpos (measure_mono _)
  intro ω hω _
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_, by simp⟩
    simp [degree_tree, hω.1]
  · intro k hk
    have hk0 : k = 0 := by simpa using hk
    subst k
    norm_num
  · norm_num [position, hω.2]


end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
