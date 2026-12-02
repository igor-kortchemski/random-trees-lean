/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxExit
import all BGW.BranchingRandomWalk.CriticalDaryInverseSpineLimitRealizationAuxWindowInterface

/-! # Exit sums along the marked spine

Overshoot integrals are sums over exit addresses. On a regular marked spine, the killed first
upper exits are the spine exit and the killed exits of the active off-spine sibling subfields. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Classical

namespace BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization

open BGW.LocallyFinite

local instance daryInverseSpineExitSumMeasurableSpaceListNat : MeasurableSpace (List ℕ) := ⊤

/-! ## Overshoot integrals as address sums -/

private theorem tsum_generation_filter (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (ω : ReproductionField) (P :
  Address
  → Prop)
    [DecidablePred P] (G : Address → ℝ≥0∞) :
    ∑' n : ℕ, ∑ u ∈ (generation (tree ω) n).filter P, G u =
      ∑' u : Address, if Present (tree ω) u ∧ P u then G u else 0 := by
  rw [← (Equiv.sigmaFiberEquiv List.length).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun n => ?_
  refine Eq.trans ?_ (tsum_subtype {u : Address | u.length = n}
    (fun u => if Present (tree ω) u ∧ P u then G u else 0)).symm
  symm
  rw [tsum_eq_sum (s := (generation (tree ω) n).filter P)]
  · refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hg, hp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hpres, hlen⟩ := (mem_generation _ _ _).mp hg
    simp [hpres, hp, hlen]
  · intro u hu
    rw [Set.indicator_apply]
    split_ifs with h1 h2
    · exact absurd (Finset.mem_filter.mpr ⟨(mem_generation _ _ _).mpr ⟨h2.1, h1⟩, h2.2⟩) hu
    · rfl
    · rfl

private theorem lintegral_sum_dirac (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (ω : ReproductionField) (P : Address
  →
  Prop)
    [DecidablePred P] (φ : Address → ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂(Measure.sum fun n : ℕ =>
      ∑ u ∈ (generation (tree ω) n).filter P, Measure.dirac (φ u)) =
      ∑' u : Address, if Present (tree ω) u ∧ P u then g (φ u) else 0 := by
  rw [lintegral_sum_measure]
  simp_rw [lintegral_finsetSum_measure, lintegral_dirac]
  exact tsum_generation_filter _d₀ _hd₀ ω P (fun u => g (φ u))

private theorem lintegral_map_sum_dirac (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (ω : ReproductionField) (P :
  Address → Prop)
    [DecidablePred P] (φ : Address → ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(Measure.sum fun n : ℕ =>
      ∑ u ∈ (generation (tree ω) n).filter P, Measure.dirac u).map φ =
      ∑' u : Address, if Present (tree ω) u ∧ P u then g (φ u) else 0 := by
  let _ : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩
  rw [lintegral_map hg (measurable_of_countable _), lintegral_sum_measure]
  simp_rw [lintegral_finsetSum_measure, lintegral_dirac]
  exact tsum_generation_filter _d₀ _hd₀ ω P (fun u => g (φ u))

/-- Killed overshoot integrals are sums over killed first-exit addresses. -/
private theorem lintegral_overshoot_eq_tsum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω :
  ReproductionField)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂highBarrierOvershootMeasure L x ω =
      ∑' u, if criticalUpperExit L x ω u then g (position x ω u - L) else 0 := by
  rw [highBarrierOvershootMeasure, lintegral_sum_dirac _d₀ _hd₀]
  exact tsum_congr fun u => if_congr Iff.rfl rfl rfl

/-- Good killed overshoot integrals are sums over good killed first-exit addresses. -/
private theorem lintegral_goodOvershoot_eq_tsum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c L x : ℝ) (ω :
  ReproductionField)
    (g : ℝ → ℝ≥0∞) :
    ∫⁻ y, g y ∂criticalDaryHighBarrierGoodOvershootMeasure _d₀ _hd₀ c L x ω =
      ∑' u, if criticalUpperExit L x ω u then
        (if GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c /
          (sharedShiftCriticalTilt _d₀)) x ω u
          then g (position x ω u - L) else 0) else 0 := by
  rw [criticalDaryHighBarrierGoodOvershootMeasure, tiltedHighBarrierGoodOvershootMeasure,
    lintegral_sum_dirac _d₀ _hd₀]
  refine tsum_congr fun u => ?_
  by_cases h1 : criticalUpperExit L x ω u
  · have hp : Present (tree ω) u := h1.1
    by_cases h2 : GoodSiblingPath (sharedShiftCriticalTilt _d₀)
        (L + 2 * Real.log c / (sharedShiftCriticalTilt _d₀)) x ω u
    · simp [hp, h1, h2]
    · simp [hp, h1, h2]
  · simp [h1]

/-- Nonkilled overshoot integrals are sums over nonkilled first-exit addresses. -/
private theorem lintegral_nonkilledOvershoot_eq_tsum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L y : ℝ) (F :
  ReproductionField)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂nonkilledHighBarrierOvershootMeasure L y F =
      ∑' u, if Present (tree F) u ∧ ((∀ k < u.length, position y F (u.take k) ≤ L) ∧
        L < position y F u) then g (position y F u - L) else 0 := by
  rw [nonkilledHighBarrierOvershootMeasure, nonkilledHighBarrierExitAddressMeasure]
  exact (lintegral_map_sum_dirac _d₀ _hd₀ F _ _ hg).trans (tsum_congr fun u => if_congr Iff.rfl rfl
    rfl)

/-- Good nonkilled overshoot integrals are sums over good nonkilled first-exit addresses. -/
private theorem lintegral_nonkilledGoodOvershoot_eq_tsum (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (c L y : ℝ) (F :
  ReproductionField)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g t ∂nonkilledTiltedHighBarrierGoodOvershootMeasure (sharedShiftCriticalTilt _d₀) c L y F
      =
      ∑' u, if Present (tree F) u ∧ (((∀ k < u.length, position y F (u.take k) ≤ L) ∧
        L < position y F u) ∧
        GoodSiblingPath (sharedShiftCriticalTilt _d₀) (L + 2 * Real.log c / (sharedShiftCriticalTilt
          _d₀)) y F u)
      then g (position y F u - L) else 0 := by
  rw [nonkilledTiltedHighBarrierGoodOvershootMeasure,
    nonkilledTiltedHighBarrierGoodExitAddressMeasure]
  refine (lintegral_map_sum_dirac _d₀ _hd₀ F _ _ hg).trans (tsum_congr fun u => ?_)
  by_cases hp : Present (tree F) u <;>
    simp [criticalFirstUpperExit, hp, and_assoc]

/-! ## Addresses below a vertex -/

private theorem present_append (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (ω : ReproductionField) (v u : Address) :
    Present (tree ω) (v ++ u) ↔
      Present (tree ω) v ∧ Present (tree (criticalDescendantField ω v)) u := by
  induction v generalizing ω with
  | nil => simp
  | cons j v ih =>
    simp only [List.cons_append, present_cons, criticalDescendantField_cons]
    by_cases hj : 1 ≤ j ∧ j ≤ degree (tree ω)
    · rw [child_tree_eq ω ⟨hj.1, by simpa only [degree_tree] using hj.2⟩, ih]
      tauto
    · constructor
      · rintro ⟨h1, h2, -⟩
        exact absurd ⟨h1, h2⟩ hj
      · rintro ⟨⟨h1, h2, -⟩, -⟩
        exact absurd ⟨h1, h2⟩ hj

private theorem position_append (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (x : ℝ) (ω : ReproductionField) (v u :
  Address) :
    position x ω (v ++ u) = position (position x ω v) (criticalDescendantField ω v) u := by
  induction v generalizing x ω with
  | nil => rfl
  | cons j v ih =>
    simp only [List.cons_append, position_cons, criticalDescendantField_cons]
    exact ih (x + (ω []).2 (j - 1)) (subfield ω j)

private theorem present_append_singleton (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {ω : ReproductionField} {v :
  Address} {j : ℕ}
    (hv : Present (tree ω) v) :
    Present (tree ω) (v ++ [j]) ↔ 1 ≤ j ∧ j ≤ (ω v).1 := by
  rw [present_append _d₀ _hd₀, present_cons, degree_tree, criticalDescendantField_apply,
    List.append_nil]
  simp [hv]

/-- The edge test of `GoodSiblingPath` at a vertex `q` entered next through child `j`. -/
private theorem goodSiblingPath_iff (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField) (u
  :
  Address) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x ω u ↔
      ∀ k (hk : k < u.length), windowSiblingWeight _d₀ _hd₀ (ω (u.take k)) u[k] ≤
        Real.exp (sharedShiftCriticalTilt _d₀ * (L - position x ω (u.take k)) / 2) := by
  constructor
  · intro h k hk
    exact h ⟨k, hk⟩
  · intro h k
    exact h k.val k.isLt

private theorem goodSiblingPath_append (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (L x : ℝ) (ω : ReproductionField)
  (v
  u : Address) :
    GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x ω (v ++ u) ↔
      GoodSiblingPath (sharedShiftCriticalTilt _d₀) L x ω v ∧
        GoodSiblingPath (sharedShiftCriticalTilt _d₀) L (position x ω v)
          (criticalDescendantField ω v) u := by
  simp only [goodSiblingPath_iff _d₀ _hd₀]
  have htake (k : ℕ) : (v ++ u).take (v.length + k) = v ++ u.take k := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  have hget (k : ℕ) (hk : k < u.length) (hk' : v.length + k < (v ++ u).length) :
      (v ++ u)[v.length + k] = u[k] := by
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · have h' := h k (by simp; omega)
      rwa [List.take_append_of_le_length hk.le, List.getElem_append_left hk] at h'
    · have h' := h (v.length + k) (by simp; omega)
      rw [htake, hget k hk] at h'
      rw [criticalDescendantField_apply, ← position_append _d₀ _hd₀]
      exact h'
  · rintro ⟨hv, hu⟩ k hk
    by_cases hkv : k < v.length
    · rw [List.take_append_of_le_length hkv.le, List.getElem_append_left hkv]
      exact hv k hkv
    · obtain ⟨i, rfl⟩ : ∃ i, k = v.length + i := ⟨k - v.length, by omega⟩
      have hi : i < u.length := by simp at hk; omega
      rw [htake, hget i hi, position_append _d₀ _hd₀, ← criticalDescendantField_apply ω v (u.take
        i)]
      exact hu i hi

/-! ## The marked spine and its siblings -/

/-- Regularity of the marked spine used by the exit decomposition. -/
private structure SpineRegular (L x : ℝ) (m : CriticalMarkedField) : Prop where
  ray : ∀ n, Present (tree m.1) (criticalSpineAddress m.2 n)
  nonneg : ∀ n, 0 ≤ criticalMarkedPosition x m n
  cross : L < criticalMarkedPosition x m (criticalUpperSpineTime L x m)

private theorem markedPosition_le_of_lt (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m :
  CriticalMarkedField}
  {n : ℕ}
    (hn : n < criticalUpperSpineTime L x m) : criticalMarkedPosition x m n ≤ L :=
  not_lt.mp (Nat.notMem_of_lt_sInf hn)

/-- The address of the off-spine sibling `(k,j)`. -/
private def sib (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (m : CriticalMarkedField) (kj : ℕ × ℕ) : Address :=
  criticalSpineAddress m.2 kj.1 ++ [kj.2]

private theorem length_sib (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (m : CriticalMarkedField) (kj : ℕ × ℕ) :
    (sib _d₀ _hd₀ m kj).length = kj.1 + 1 := by
  simp [sib]

private theorem take_sib_append_of_le (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (m : CriticalMarkedField) (kj : ℕ ×
  ℕ) (u : Address)
    {i : ℕ} (hi : i ≤ kj.1) :
    (sib _d₀ _hd₀ m kj ++ u).take i = criticalSpineAddress m.2 i := by
  rw [List.take_append_of_le_length (by rw [length_sib _d₀ _hd₀]; omega), sib,
    List.take_append_of_le_length (by simpa using hi), take_criticalSpineAddress m.2 hi]

private theorem take_sib_append_add (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) (m : CriticalMarkedField) (kj : ℕ ×
  ℕ)
  (u : Address)
    (i : ℕ) : (sib _d₀ _hd₀ m kj ++ u).take (kj.1 + 1 + i) = sib _d₀ _hd₀ m kj ++ u.take i := by
  rw [List.take_append, List.take_of_length_le (by rw [length_sib _d₀ _hd₀]; omega), length_sib _d₀
    _hd₀,
    Nat.add_sub_cancel_left]

private theorem offSpineSibling_bounds (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m :
  CriticalMarkedField}
  {kj : ℕ × ℕ}
    (hkj : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj) :
    kj.1 < criticalUpperSpineTime L x m ∧ 1 ≤ kj.2 ∧ kj.2 ≠ m.2 kj.1 ∧
      kj.2 ≤ (m.1 (criticalSpineAddress m.2 kj.1)).1 := by
  obtain ⟨hk, hj1, hjs, hjc⟩ := hkj
  have hk' : kj.1 < criticalUpperSpineTime L x m := hk
  refine ⟨hk', hj1, ?_, ?_⟩
  · simpa [criticalStoppedSpineData, hk'] using hjs
  · simpa [criticalStoppedSpineData, hk', restrictActive_count] using hjc

private theorem offSpineSibling_of_bounds (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m :
  CriticalMarkedField} {kj : ℕ × ℕ}
    (hk : kj.1 < criticalUpperSpineTime L x m) (hj1 : 1 ≤ kj.2) (hjs : kj.2 ≠ m.2 kj.1)
    (hjc : kj.2 ≤ (m.1 (criticalSpineAddress m.2 kj.1)).1) :
    criticalOffSpineSibling (criticalStoppedSpineData L x m) kj := by
  refine ⟨hk, hj1, ?_, ?_⟩
  · simpa [criticalStoppedSpineData, hk] using hjs
  · simpa [criticalStoppedSpineData, hk, restrictActive_count] using hjc

private theorem upperExit_spine (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m : CriticalMarkedField} (hm :
  SpineRegular L x m) :
    criticalUpperExit L x m.1 (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) := by
  refine ⟨hm.ray _, fun k hk => ?_, hm.cross⟩
  rw [length_criticalSpineAddress] at hk
  rw [take_criticalSpineAddress m.2 hk.le]
  exact ⟨hm.nonneg k, markedPosition_le_of_lt _d₀ _hd₀ hk⟩

private theorem upperExit_sibling (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m : CriticalMarkedField}
  (hm :
  SpineRegular L x m)
    {kj : ℕ × ℕ} (hkj : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj)
    {u : Address} (hu : criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
      (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) u) :
    criticalUpperExit L x m.1 (sib _d₀ _hd₀ m kj ++ u) := by
  obtain ⟨hk, hj1, -, hjc⟩ := offSpineSibling_bounds _d₀ _hd₀ hkj
  have hsib : Present (tree m.1) (sib _d₀ _hd₀ m kj) :=
    (present_append_singleton _d₀ _hd₀ (hm.ray kj.1)).mpr ⟨hj1, hjc⟩
  refine ⟨(present_append _d₀ _hd₀ _ _ _).mpr ⟨hsib, hu.1⟩, fun i hi => ?_, ?_⟩
  · rw [List.length_append, length_sib _d₀ _hd₀] at hi
    by_cases hik : i ≤ kj.1
    · rw [take_sib_append_of_le _d₀ _hd₀ m kj u hik]
      exact ⟨hm.nonneg i, markedPosition_le_of_lt _d₀ _hd₀ (lt_of_le_of_lt hik hk)⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = kj.1 + 1 + i' := ⟨i - (kj.1 + 1), by omega⟩
      rw [take_sib_append_add _d₀ _hd₀, position_append _d₀ _hd₀]
      exact hu.2.1 i' (by omega)
  · rw [position_append _d₀ _hd₀]
    exact hu.2.2

private theorem sib_append_ne_spine (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {m : CriticalMarkedField} {kj : ℕ ×
  ℕ}
    (hjs : kj.2 ≠ m.2 kj.1) (u : Address) (n : ℕ) :
    sib _d₀ _hd₀ m kj ++ u ≠ criticalSpineAddress m.2 n := by
  intro h
  have hlen := congrArg List.length h
  rw [List.length_append, length_sib _d₀ _hd₀, length_criticalSpineAddress] at hlen
  have h2 := congrArg (List.take (kj.1 + 1)) h
  rw [take_criticalSpineAddress m.2 (by omega : kj.1 + 1 ≤ n), criticalSpineAddress_succ,
    List.take_left' (length_sib _d₀ _hd₀ m kj), sib] at h2
  exact hjs (List.singleton_inj.mp (List.append_cancel_left h2))

private theorem sib_append_inj (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {m : CriticalMarkedField} {kj kj' : ℕ × ℕ}
    (hjs : kj.2 ≠ m.2 kj.1) (hjs' : kj'.2 ≠ m.2 kj'.1) {u u' : Address}
    (h : sib _d₀ _hd₀ m kj ++ u = sib _d₀ _hd₀ m kj' ++ u') : kj = kj' ∧ u = u' := by
  have hk : kj.1 = kj'.1 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 := congrArg (List.take (kj.1 + 1)) h
      rw [List.take_left' (length_sib _d₀ _hd₀ m kj), take_sib_append_of_le _d₀ _hd₀ m kj' u' (by
        omega),
        criticalSpineAddress_succ, sib] at h2
      exact hjs (List.singleton_inj.mp (List.append_cancel_left h2))
    · have h2 := congrArg (List.take (kj'.1 + 1)) h
      rw [List.take_left' (length_sib _d₀ _hd₀ m kj'), take_sib_append_of_le _d₀ _hd₀ m kj u (by
        omega),
        criticalSpineAddress_succ, sib] at h2
      exact hjs' (List.singleton_inj.mp (List.append_cancel_left h2)).symm
  have h2 := congrArg (List.take (kj.1 + 1)) h
  rw [List.take_left' (length_sib _d₀ _hd₀ m kj), hk, List.take_left' (length_sib _d₀ _hd₀ m kj'),
    sib, sib,
    hk] at h2
  have hj : kj.2 = kj'.2 := List.singleton_inj.mp (List.append_cancel_left h2)
  have hkj : kj = kj' := Prod.ext hk hj
  subst hkj
  exact ⟨rfl, List.append_cancel_left h⟩

/-- Every killed exit other than the spine exit lies in a unique active sibling subfield. -/
private theorem exists_sibling_of_upperExit (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m :
  CriticalMarkedField}
    (hm : SpineRegular L x m) {u : Address} (hu : criticalUpperExit L x m.1 u)
    (hne : u ≠ criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) :
    ∃ kj : ℕ × ℕ, ∃ v : Address,
      criticalOffSpineSibling (criticalStoppedSpineData L x m) kj ∧
      criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
        (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v ∧ u = sib _d₀ _hd₀ m kj ++ v := by
  have hex : ∃ k, ¬(∃ hk : k < u.length, u[k] = m.2 k) := ⟨u.length, fun ⟨hk, _⟩ => by omega⟩
  let k := Nat.find hex
  have hkmin (i : ℕ) (hi : i < k) : ∃ hk : i < u.length, u[i] = m.2 i :=
    not_not.mp (Nat.find_min hex hi)
  have hkspec : ¬(∃ hk : k < u.length, u[k] = m.2 k) := Nat.find_spec hex
  have hku : k ≤ u.length := by
    by_contra h
    obtain ⟨hl, -⟩ := hkmin u.length (by omega)
    omega
  have htake (i : ℕ) (hi : i ≤ k) : u.take i = criticalSpineAddress m.2 i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hl, he⟩ := hkmin i (by omega)
      rw [List.take_add_one, ih (by omega), List.getElem?_eq_getElem hl, he,
        criticalSpineAddress_succ]
      rfl
  have hpos (i : ℕ) (hi : i < u.length) (hik : i ≤ k) :
      criticalMarkedPosition x m i ≤ L := by
    have := (hu.2.1 i hi).2
    rwa [htake i hik] at this
  rcases Nat.eq_or_lt_of_le hku with heq | hlt
  · exfalso
    apply hne
    have hu' : u = criticalSpineAddress m.2 u.length := by
      rw [← htake u.length (by omega), List.take_length]
    have htime : criticalUpperSpineTime L x m = u.length := by
      apply le_antisymm
      · apply Nat.sInf_le
        change L < position x m.1 (criticalSpineAddress m.2 u.length)
        rw [← hu']
        exact hu.2.2
      · by_contra hlt'
        push Not at hlt'
        exact absurd hm.cross (not_lt.mpr (hpos _ hlt' (by omega)))
    rw [htime]
    exact hu'
  · have hj : u[k] ≠ m.2 k := fun h => hkspec ⟨hlt, h⟩
    have hk : k < criticalUpperSpineTime L x m := by
      by_contra hle
      push Not at hle
      exact absurd hm.cross (not_lt.mpr (hpos _ (by omega) (by omega)))
    let kj : ℕ × ℕ := (k, u[k])
    let v := u.drop (k + 1)
    have hdecomp : u = sib _d₀ _hd₀ m kj ++ v := by
      change u = (criticalSpineAddress m.2 k ++ [u[k]]) ++ u.drop (k + 1)
      rw [← htake k le_rfl, List.append_assoc, List.singleton_append,
        ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    have hpres := hu.1
    rw [hdecomp, present_append _d₀ _hd₀] at hpres
    have hchild := (present_append_singleton _d₀ _hd₀ (hm.ray k)).mp hpres.1
    refine ⟨kj, v, offSpineSibling_of_bounds _d₀ _hd₀ hk hchild.1 hj hchild.2, ⟨hpres.2, ?_, ?_⟩,
      hdecomp⟩
    · intro i hi
      have h := hu.2.1 (k + 1 + i) (by
        have : u.length = k + 1 + v.length := by
          rw [hdecomp, List.length_append, length_sib _d₀ _hd₀]
        omega)
      rw [hdecomp, show k + 1 + i = kj.1 + 1 + i from rfl, take_sib_append_add _d₀ _hd₀,
        position_append _d₀ _hd₀] at h
      exact h
    · have h := hu.2.2
      rwa [hdecomp, position_append _d₀ _hd₀] at h

/-- Killed exit sums split into the spine exit and the active sibling subfields. -/
private theorem tsum_upperExit_decomp (_d₀ : ℕ) (_hd₀ : 2 ≤ _d₀) {L x : ℝ} {m : CriticalMarkedField}
    (hm : SpineRegular L x m) (F : Address → ℝ≥0∞) :
    (∑' u, if criticalUpperExit L x m.1 u then F u else 0) =
      F (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)) +
      ∑' kj : ℕ × ℕ, if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
        ∑' v, (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
          (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v then F (sib _d₀ _hd₀ m kj ++ v) else
            0)
      else 0 := by
  rw [ENNReal.tsum_eq_add_tsum_ite (criticalSpineAddress m.2 (criticalUpperSpineTime L x m)),
    ite_eq_left (upperExit_spine _d₀ _hd₀ hm)]
  congr 1
  have hsplit : (∑' kj : ℕ × ℕ,
      if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
        ∑' v, (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
          (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v then F (sib _d₀ _hd₀ m kj ++ v) else
            0)
      else 0) = ∑' p : (ℕ × ℕ) × Address,
        if criticalOffSpineSibling (criticalStoppedSpineData L x m) p.1 then
          (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m p.1))
            (criticalDescendantField m.1 (sib _d₀ _hd₀ m p.1)) p.2 then F (sib _d₀ _hd₀ m p.1 ++
              p.2)
              else 0)
        else 0 := by
    have h : (∑' p : (ℕ × ℕ) × Address,
        if criticalOffSpineSibling (criticalStoppedSpineData L x m) p.1 then
          (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m p.1))
            (criticalDescendantField m.1 (sib _d₀ _hd₀ m p.1)) p.2 then F (sib _d₀ _hd₀ m p.1 ++
              p.2)
              else 0)
        else 0) = ∑' kj : ℕ × ℕ, ∑' v : Address,
          if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
            (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
              (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v then F (sib _d₀ _hd₀ m kj ++ v)
                else
                0)
          else 0 :=
      ENNReal.tsum_prod (f := fun kj v =>
        if criticalOffSpineSibling (criticalStoppedSpineData L x m) kj then
          (if criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
            (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v then F (sib _d₀ _hd₀ m kj ++ v)
              else 0)
        else 0)
    rw [h]
    refine tsum_congr fun kj => ?_
    by_cases hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj
    · simp only [ite_eq_left hs]
    · simp only [ite_eq_right hs, tsum_zero]
  rw [hsplit]
  refine tsum_eq_tsum_of_ne_zero_bij (fun p => sib _d₀ _hd₀ m p.1.1 ++ p.1.2) ?_ ?_ ?_
  · rintro ⟨⟨kj, v⟩, hp⟩ ⟨⟨kj', v'⟩, hp'⟩ h
    have hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj := by
      by_contra hs
      exact hp (by simp [hs])
    have hs' : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj' := by
      by_contra hs'
      exact hp' (by simp [hs'])
    obtain ⟨h1, h2⟩ := sib_append_inj _d₀ _hd₀ (offSpineSibling_bounds _d₀ _hd₀ hs).2.2.1
      (offSpineSibling_bounds _d₀ _hd₀ hs').2.2.1 h
    subst h1
    subst h2
    rfl
  · intro u hu
    rw [Function.mem_support] at hu
    have hne : u ≠ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) := by
      rintro rfl
      exact hu (ite_eq_left rfl)
    rw [ite_eq_right hne] at hu
    have he : criticalUpperExit L x m.1 u := by
      by_contra he
      exact hu (ite_eq_right he)
    rw [ite_eq_left he] at hu
    obtain ⟨kj, v, hs, hev, rfl⟩ := exists_sibling_of_upperExit _d₀ _hd₀ hm he hne
    refine ⟨⟨(kj, v), ?_⟩, rfl⟩
    rw [Function.mem_support, ite_eq_left hs, ite_eq_left hev]
    exact hu
  · rintro ⟨⟨kj, v⟩, hp⟩
    rw [Function.mem_support] at hp
    have hs : criticalOffSpineSibling (criticalStoppedSpineData L x m) kj := by
      by_contra hs
      exact hp (ite_eq_right hs)
    rw [ite_eq_left hs] at hp
    have hev : criticalUpperExit L (position x m.1 (sib _d₀ _hd₀ m kj))
        (criticalDescendantField m.1 (sib _d₀ _hd₀ m kj)) v := by
      by_contra hev
      exact hp (ite_eq_right hev)
    have hne : sib _d₀ _hd₀ m kj ++ v ≠ criticalSpineAddress m.2 (criticalUpperSpineTime L x m) :=
      sib_append_ne_spine _d₀ _hd₀ (offSpineSibling_bounds _d₀ _hd₀ hs).2.2.1 v _
    dsimp only
    rw [ite_eq_right hne, ite_eq_left (upperExit_sibling _d₀ _hd₀ hm hs hev), ite_eq_left hs,
      ite_eq_left hev]

end BGW.BranchingRandomWalk.CriticalDaryInverseSpineRealization
