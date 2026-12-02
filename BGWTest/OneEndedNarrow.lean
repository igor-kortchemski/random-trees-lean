/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Spine.OneEnded
/-! # Narrow checks for one-ended size-biased trees -/
@[expose] public section
noncomputable section
open MeasureTheory BGW
open scoped ENNReal BigOperators
namespace BGWTest.OneEndedNarrow
open BGW.LocallyFinite BGW.Spine

/-- A `{0,d}` offspring PMF with mass `p` at `d` and `1-p` at zero. Test fixture only. -/
private noncomputable def zeroTwoPMF (d : ℕ) (p : ℝ≥0∞) (hp : p ≤ 1) : PMF ℕ :=
  (PMF.ofFintype (fun b : Bool => cond b p (1 - p)) (by simp [hp])).map
    (fun b => cond b d 0)

/-- Critical binary offspring: mass 1/2 at 0 and at 2. -/
private noncomputable def criticalBinaryPMF : PMF ℕ :=
  zeroTwoPMF 2 (2 : ℝ≥0∞)⁻¹ (by norm_num)

/-- Subcritical binary offspring: mass 3/4 at 0 and 1/4 at 2. -/
private noncomputable def subcriticalBinaryPMF : PMF ℕ :=
  zeroTwoPMF 2 (4 : ℝ≥0∞)⁻¹ (by norm_num)

/-- A critical `{0,1,2}` fixture with masses `1/4, 1/2, 1/4`. Test fixture only. -/
private noncomputable def mixedUnaryBinaryPMF : PMF ℕ :=
  PMF.ofFinset
    (fun n => if n = 0 then (1 / 4 : ℝ≥0∞) else if n = 1 then (1 / 2 : ℝ≥0∞) else
      if n = 2 then (1 / 4 : ℝ≥0∞) else 0)
    {0, 1, 2} (by
      norm_num
      have h4 : (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 := by
        rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
        norm_num
      rw [h4]
      calc
        (2 : ℝ≥0∞)⁻¹ / 2 + ((2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ / 2) =
            ((2 : ℝ≥0∞)⁻¹ / 2 + (2 : ℝ≥0∞)⁻¹ / 2) + (2 : ℝ≥0∞)⁻¹ := by
              ac_rfl
        _ = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by rw [ENNReal.add_halves]
        _ = 1 := ENNReal.inv_two_add_inv_two)
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rcases ha with ⟨ha0, ha1, ha2⟩
      simp [ha0, ha1, ha2])

/-- Critical binary mean, computed as a finite sum. -/
private theorem criticalBinary_sum : offspringMean criticalBinaryPMF.toMeasure = 1 := by
  rw [offspringMean_toMeasure, tsum_eq_sum (s := {0, 2})]
  · norm_num [criticalBinaryPMF, zeroTwoPMF]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [criticalBinaryPMF, zeroTwoPMF, hk.1, hk.2]

/-- Critical binary mean. -/
private theorem criticalBinary_mean : offspringMean criticalBinaryPMF.toMeasure = 1 :=
  criticalBinary_sum

/-- Positive critical binary mean. -/
private theorem criticalBinary_hm0 : offspringMean criticalBinaryPMF.toMeasure ≠ 0 := by
  rw [criticalBinary_mean]
  exact one_ne_zero

/-- Finite critical binary mean. -/
private theorem criticalBinary_hmfin : offspringMean criticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [criticalBinary_mean]
  exact ENNReal.one_ne_top

/-- The critical binary law does not put full mass on one (the `hne` hypothesis of
`ae_offSpineFinite_jointLaw`). -/
private theorem criticalBinary_one_ne_one : criticalBinaryPMF.toMeasure {1} ≠ 1 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
  norm_num [criticalBinaryPMF, zeroTwoPMF]

/-- Subcritical binary mean, computed as a finite sum. -/
private theorem subcriticalBinary_sum :
    offspringMean subcriticalBinaryPMF.toMeasure = (2 : ℝ≥0∞)⁻¹ := by
  rw [offspringMean_toMeasure, tsum_eq_sum (s := {0, 2})]
  · norm_num [subcriticalBinaryPMF, zeroTwoPMF]
    rw [show (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 by
      rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
      norm_num]
    exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [subcriticalBinaryPMF, zeroTwoPMF, hk.1, hk.2]

/-- Subcritical binary mean. -/
private theorem subcriticalBinary_mean :
    offspringMean subcriticalBinaryPMF.toMeasure = (2 : ℝ≥0∞)⁻¹ :=
  subcriticalBinary_sum

/-- Positive subcritical binary mean. -/
private theorem subcriticalBinary_hm0 : offspringMean subcriticalBinaryPMF.toMeasure ≠ 0 := by
  rw [subcriticalBinary_mean]
  exact ENNReal.inv_ne_zero.mpr (by norm_num)

/-- Finite subcritical binary mean. -/
private theorem subcriticalBinary_hmfin : offspringMean subcriticalBinaryPMF.toMeasure ≠ ⊤ := by
  rw [subcriticalBinary_mean]
  exact ENNReal.inv_ne_top.mpr (by norm_num)

/-- The subcritical binary law does not put full mass on one (the `hne` hypothesis of
`ae_offSpineFinite_jointLaw`). -/
private theorem subcriticalBinary_one_ne_one : subcriticalBinaryPMF.toMeasure {1} ≠ 1 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
  norm_num [subcriticalBinaryPMF, zeroTwoPMF]

/-- Mixed unary/binary mean. -/
private theorem mixedUnaryBinary_mean : offspringMean mixedUnaryBinaryPMF.toMeasure = 1 := by
  rw [offspringMean_toMeasure, tsum_eq_sum (s := {0, 1, 2})]
  · norm_num [mixedUnaryBinaryPMF]
    rw [show (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ / 2 by
      rw [div_eq_mul_inv, ← ENNReal.mul_inv (by norm_num) (by norm_num)]
      norm_num]
    rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num), ENNReal.inv_two_add_inv_two]
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rcases hk with ⟨hk0, hk1, hk2⟩
    simp [mixedUnaryBinaryPMF, hk0, hk1, hk2]

/-- Positive mixed unary/binary mean. -/
private theorem mixedUnaryBinary_hm0 : offspringMean mixedUnaryBinaryPMF.toMeasure ≠ 0 := by
  rw [mixedUnaryBinary_mean]
  exact one_ne_zero

/-- Finite mixed unary/binary mean. -/
private theorem mixedUnaryBinary_hmfin : offspringMean mixedUnaryBinaryPMF.toMeasure ≠ ⊤ := by
  rw [mixedUnaryBinary_mean]
  exact ENNReal.one_ne_top

/-- The mixed fixture has positive unary mass. -/
private theorem mixedUnaryBinary_one_pos : 0 < mixedUnaryBinaryPMF.toMeasure {1} := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
  norm_num [mixedUnaryBinaryPMF]

/-- The mixed fixture has unary mass strictly below one. -/
private theorem mixedUnaryBinary_one_lt_one : mixedUnaryBinaryPMF.toMeasure {1} < 1 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 1)]
  norm_num [mixedUnaryBinaryPMF]

/-- The mixed fixture discharges the nondegenerate `hne` hypothesis nontrivially. -/
private theorem mixedUnaryBinary_one_ne_one : mixedUnaryBinaryPMF.toMeasure {1} ≠ 1 :=
  ne_of_lt mixedUnaryBinary_one_lt_one

/-- Mixed unary/binary: the joint spine is infinite and all off-spine subtrees are finite. -/
private theorem mixedUnaryBinary_offSpineFinite :
    ∀ᵐ z ∂jointLaw mixedUnaryBinaryPMF.toMeasure mixedUnaryBinary_hm0 mixedUnaryBinary_hmfin,
      OffSpineFinite z.1 z.2 ∧ IsInfiniteRay z.1 z.2 := by
  have hm : offspringMean mixedUnaryBinaryPMF.toMeasure ≤ 1 := by rw [mixedUnaryBinary_mean]
  filter_upwards [ae_offSpineFinite_jointLaw _ _ _ hm mixedUnaryBinary_one_ne_one,
    ae_isInfiniteRay_jointLaw _ _ _] with z hz hr
  exact ⟨hz, hr⟩

/-- Mixed unary/binary: the tree marginal `treeLaw = jointLaw.map Prod.fst` is one-ended. -/
private theorem mixedUnaryBinary_oneEnded :
    ∀ᵐ T ∂treeLaw mixedUnaryBinaryPMF.toMeasure mixedUnaryBinary_hm0 mixedUnaryBinary_hmfin,
      OneEnded T := by
  apply ae_oneEnded_treeLaw
  · rw [mixedUnaryBinary_mean]
  · exact mixedUnaryBinary_one_ne_one

/-- A finite tree is not one-ended. -/
private theorem not_oneEnded_leaf : ¬OneEnded leaf := by
  have hf : FiniteVertices leaf := (exists_toLocallyFinite_iff leaf).mp
    ⟨BGW.PlaneTree.leaf, BGW.PlaneTree.toLocallyFinite_leaf⟩
  rintro ⟨r, hr, _⟩
  exact (exists_infiniteRay_iff_not_finiteVertices leaf).mp ⟨r, hr⟩ hf

/-- Nonconstant address hand check for consecutive one-based child indices. -/
private theorem rayAddress_incrementing_depth_three :
    rayAddress (fun n => n + 1) 3 = [1, 2, 3] := by
  rfl

/-- Nonconstant address hand check for a different first child. -/
private theorem rayAddress_two_then_one :
    rayAddress (fun n => if n = 0 then 2 else 1) 2 = [2, 1] := by
  rfl

/-- Secondary address hand check for the one-based unary ray. -/
private theorem unary_rayAddress_depth_three :
    rayAddress (fun _ => 1) 3 = [1, 1, 1] := by
  rfl

/-- Critical binary: every off-spine subtree is finite simultaneously, almost surely. -/
private theorem criticalBinary_offSpineFinite :
    ∀ᵐ z ∂jointLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin,
      OffSpineFinite z.1 z.2 ∧ IsInfiniteRay z.1 z.2 := by
  have hm : offspringMean criticalBinaryPMF.toMeasure ≤ 1 := by rw [criticalBinary_mean]
  filter_upwards [ae_offSpineFinite_jointLaw _ _ _ hm criticalBinary_one_ne_one,
    ae_isInfiniteRay_jointLaw _ _ _] with z hz hr
  exact ⟨hz, hr⟩

/-- Critical binary: the tree marginal `treeLaw = jointLaw.map Prod.fst` is almost surely
one-ended. -/
private theorem criticalBinary_oneEnded :
    ∀ᵐ T ∂treeLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin,
      OneEnded T := by
  apply ae_oneEnded_treeLaw
  · rw [criticalBinary_mean]
  · exact criticalBinary_one_ne_one

/-- Subcritical binary: every off-spine subtree is finite simultaneously, almost surely. -/
private theorem subcriticalBinary_offSpineFinite :
    ∀ᵐ z ∂jointLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0
      subcriticalBinary_hmfin,
      OffSpineFinite z.1 z.2 ∧ IsInfiniteRay z.1 z.2 := by
  have hm : offspringMean subcriticalBinaryPMF.toMeasure ≤ 1 := by
    rw [subcriticalBinary_mean]
    norm_num
  filter_upwards [ae_offSpineFinite_jointLaw _ _ _ hm subcriticalBinary_one_ne_one,
    ae_isInfiniteRay_jointLaw _ _ _] with z hz hr
  exact ⟨hz, hr⟩

/-- Subcritical binary: the tree marginal `treeLaw = jointLaw.map Prod.fst` is almost surely
one-ended. -/
private theorem subcriticalBinary_oneEnded :
    ∀ᵐ T ∂treeLaw subcriticalBinaryPMF.toMeasure subcriticalBinary_hm0
      subcriticalBinary_hmfin, OneEnded T := by
  apply ae_oneEnded_treeLaw
  · rw [subcriticalBinary_mean]
    norm_num
  · exact subcriticalBinary_one_ne_one

/-- Deterministic unary mean. -/
private theorem diracOne_mean : offspringMean (Measure.dirac 1) = 1 := by
  simp [offspringMean]

/-- Positive deterministic unary mean. -/
private theorem diracOne_hm0 : offspringMean (Measure.dirac 1) ≠ 0 := by
  rw [diracOne_mean]
  exact one_ne_zero

/-- Finite deterministic unary mean. -/
private theorem diracOne_hmfin : offspringMean (Measure.dirac 1) ≠ ⊤ := by
  rw [diracOne_mean]
  exact ENNReal.one_ne_top

/-- The separate unary case: under `δ₁` all off-spine subtrees are finite almost surely
(in fact trivially, since the tree is a single path), and the spine is an infinite ray. `hne` is
not used. -/
private theorem diracOne_offSpineFinite :
    ∀ᵐ z ∂jointLaw (Measure.dirac 1) diracOne_hm0 diracOne_hmfin,
      OffSpineFinite z.1 z.2 ∧ IsInfiniteRay z.1 z.2 := by
  filter_upwards [ae_offSpineFinite_jointLaw_diracOne diracOne_hm0 diracOne_hmfin,
    ae_isInfiniteRay_jointLaw (Measure.dirac 1) diracOne_hm0 diracOne_hmfin] with z hz hr
  exact ⟨hz, hr⟩

/-- The unary tree marginal `treeLaw = jointLaw.map Prod.fst` is almost surely one-ended. -/
private theorem diracOne_oneEnded :
    ∀ᵐ T ∂treeLaw (Measure.dirac 1) diracOne_hm0 diracOne_hmfin, OneEnded T := by
  exact ae_oneEnded_treeLaw_diracOne diracOne_hm0 diracOne_hmfin

/-- Concrete restricted law at depth zero, with spinal child one and off-spine child two. -/
private theorem criticalBinary_restrict_offSpineSubtree :
    ((jointLaw criticalBinaryPMF.toMeasure criticalBinary_hm0 criticalBinary_hmfin).restrict
        {z | z.2 0 = 1 ∧ 2 ≠ 1 ∧ Present z.1 [2]}).map
      (fun z => offSpineSubtree z 0 2) =
      (1 / 2 : ℝ≥0∞) • bienaymeLaw criticalBinaryPMF.toMeasure := by
  let μ := criticalBinaryPMF.toMeasure
  let ν := jointLaw μ criticalBinary_hm0 criticalBinary_hmfin
  let C : Set (Tree × (ℕ → ℕ)) := {z | z.2 0 = 1 ∧ 2 ≠ 1 ∧ Present z.1 [2]}
  have hd (k : ℕ) : MeasurableSet {z : Tree × (ℕ → ℕ) | degree z.1 = k} :=
    (continuous_degree.measurable.comp measurable_fst) (measurableSet_singleton k)
  have hCm : MeasurableSet C := by
    have he : C = {z | z.2 0 = 1} ∩ {z | 2 ≠ 1} ∩ {z | 2 ≤ degree z.1} := by
      ext z
      simp [C, Present]
    rw [he]
    exact ((((measurable_pi_apply 0).comp measurable_snd) (measurableSet_singleton 1)).inter
      (MeasurableSet.const _)).inter
        (measurableSet_le measurable_const (continuous_degree.measurable.comp measurable_fst))
  have hu : C = ⋃ k, C ∩ {z | degree z.1 = k} := by ext z; simp
  have hcoeff (k : ℕ) (hk : 2 ≤ k) : ν (C ∩ {z | degree z.1 = k}) =
      μ {k} / offspringMean μ := by
    let i : Fin k := ⟨0, by omega⟩
    have he : C ∩ {z | degree z.1 = k} =
        {z | degree z.1 = k ∧ z.2 0 = i.val + 1 ∧
          (∀ a : Fin k, child z.1 (a.val + 1) ∈ (Set.univ : Set Tree)) ∧
            (fun n => z.2 (n + 1)) ∈ Set.univ} := by
      ext z
      constructor
      · rintro ⟨⟨hr, hj, hp⟩, hd⟩
        exact ⟨hd, hr, by simp, Set.mem_univ _⟩
      · rintro ⟨hd, hr, hc, ht⟩
        refine ⟨⟨hr, by norm_num, ?_⟩, hd⟩
        exact ⟨by omega, by simpa [hd] using hk, trivial⟩
    rw [he, jointLaw_root μ criticalBinary_hm0 criticalBinary_hmfin i
      (fun _ => Set.univ) (fun _ => MeasurableSet.univ) Set.univ MeasurableSet.univ]
    simp
  have hzero (k : ℕ) (hk : k ≠ 2) : ν (C ∩ {z | degree z.1 = k}) = 0 := by
    by_cases hk2 : 2 ≤ k
    · rw [hcoeff k hk2]
      have hμk : μ {k} = 0 := by
        have hk0 : k ≠ 0 := by omega
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k)]
        simp [criticalBinaryPMF, zeroTwoPMF, hk, hk0]
      rw [hμk]
      simp
    · have he : C ∩ {z | degree z.1 = k} = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hr, hj, hp⟩, hd⟩
        have hle : 2 ≤ degree z.1 := hp.2.1
        have hd' : degree z.1 = k := hd
        omega
      rw [he]
      exact measure_empty
  have hCmass : ν C = (1 / 2 : ℝ≥0∞) := by
    calc
      ν C = ∑' k, ν (C ∩ {z | degree z.1 = k}) := by
        calc
          ν C = ν (⋃ k, C ∩ {z | degree z.1 = k}) := congrArg ν hu
          _ = ∑' k, ν (C ∩ {z | degree z.1 = k}) := by
            apply measure_iUnion
            · exact fun i j hij => Set.disjoint_left.mpr fun z hzi hzj => by
                have hi : degree z.1 = i := hzi.2
                have hj : degree z.1 = j := hzj.2
                exact hij (hi.symm.trans hj)
            · exact fun k => hCm.inter (hd k)
      _ = ν (C ∩ {z | degree z.1 = 2}) := tsum_eq_single 2 hzero
      _ = μ {2} / offspringMean μ := hcoeff 2 (by omega)
      _ = (1 / 2 : ℝ≥0∞) := by
        rw [show μ {2} = (2 : ℝ≥0∞)⁻¹ by
          rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton 2)]
          simp [criticalBinaryPMF, zeroTwoPMF]]
        rw [criticalBinary_mean]
        norm_num
  have h := jointLaw_offSpineSubtree_restrict μ criticalBinary_hm0 criticalBinary_hmfin
    0 2 (fun _ => 1)
  have hset : {z | (∀ k ≤ 0, z.2 k = (fun _ => 1) k) ∧ 2 ≠ (fun _ => 1) 0 ∧
      Present z.1 (rayAddress (fun _ => 1) 0 ++ [2])} = C := by
    ext z
    simp [C, rayAddress]
  rw [hset, hCmass] at h
  change ((ν.restrict C).map (fun z => offSpineSubtree z 0 2)) =
    (1 / 2 : ℝ≥0∞) • bienaymeLaw μ
  exact h

end BGWTest.OneEndedNarrow
