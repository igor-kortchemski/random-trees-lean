/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Mathlib.Tactic.Linter.Header
import Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import Mathlib.Tactic.Linter.Style

public import BGW.Fragmentation.CodedTreeCuts

import Mathlib.Order.Interval.Set.Union

/-!
# Lebesgue intensity of the slab partition
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation.MarkedPoissonCuts

open BGW.Probability

private theorem iUnion_nat_Ioc {R : Type*} [LinearOrder R] [AddMonoidWithOne R]
    (hmono : Monotone ((↑) : ℕ → R)) (hcofinal : ∀ t : R, ∃ n : ℕ, t ≤ n) :
    (⋃ n : ℕ, Ioc (n : R) ((n + 1 : ℕ) : R)) = Ioi 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht
    exact (by simpa using hmono (Nat.zero_le n) : (0 : R) ≤ n).trans_lt hn.1
  · intro ht
    obtain ⟨N, hN⟩ := hcofinal t
    have h := Ioc_subset_biUnion_Ioc N ((↑) : ℕ → R) (show t ∈ Ioc _ _ from ⟨by
      simpa using ht, hN⟩)
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact mem_iUnion_of_mem n (mem_iUnion.mp hn).choose_spec

private theorem disjoint_nat_Ioc {R : Type*} [LinearOrder R] [AddMonoidWithOne R]
    (hmono : Monotone ((↑) : ℕ → R)) :
    Pairwise (Function.onFun Disjoint fun n : ℕ => Ioc (n : R) ((n + 1 : ℕ) : R)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le (hmono h)
  · exact (Ioc_disjoint_Ioc_of_le (hmono h)).symm

private theorem lebNN_zero_atom : lebNN ({0} : Set ℝ≥0) = 0 := by
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [lebNN, e.comap_apply]
  simp

/-- The nonnegative time measure has a countable cover by finite intervals. -/
theorem sigmaFinite_time : SigmaFinite lebNN := by
  refine Measure.sigmaFinite_of_countable (S := range (fun n : ℕ => Iic (n : ℝ≥0)))
    (countable_range _) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    have he : Iic (n : ℝ≥0) = Ioc 0 (n : ℝ≥0) ∪ {0} := by
      ext t
      rcases eq_or_lt_of_le t.2 with ht | ht
      · have : t = 0 := NNReal.eq (by simpa using ht.symm)
        simp [this]
      · simp
    change lebNN (Iic (n : ℝ≥0)) < ⊤
    rw [he]
    apply (measure_union_le _ _).trans_lt
    rw [lebNN_zero_atom, add_zero, lebNN_Ioc]
    exact ENNReal.coe_lt_top
  · rw [sUnion_range]
    refine eq_univ_iff_forall.mpr fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact mem_iUnion_of_mem n hn.le

private theorem time_partition :
    lebNN = Measure.sum
      (fun n : ℕ => lebNN.restrict (Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0))) := by
  rw [← Measure.restrict_iUnion (disjoint_nat_Ioc (R := ℝ≥0) Nat.mono_cast)
    (fun _ => measurableSet_Ioc),
    iUnion_nat_Ioc Nat.mono_cast (fun t : ℝ≥0 => (exists_nat_gt t).imp fun _ h => h.le)]
  symm
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  have h : {x : ℝ≥0 | ¬ x ∈ Ioi 0} = {0} := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioi, mem_singleton_iff, not_lt]
    exact ⟨fun h => le_antisymm h bot_le, fun h => h.le⟩
  rw [h, lebNN_zero_atom]

private theorem offset_partition (L : ℝ) :
    volume.restrict (Ioo 0 L) =
      Measure.sum
        (fun n : ℕ => volume.restrict (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) ∩ Ioo 0 L)) := by
  have hpart : (volume : Measure ℝ).restrict (Ioi 0) =
      Measure.sum (fun n : ℕ => volume.restrict (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ))) := by
    rw [← Measure.restrict_iUnion (disjoint_nat_Ioc (R := ℝ) Nat.mono_cast)
      (fun _ => measurableSet_Ioc),
      iUnion_nat_Ioc Nat.mono_cast (fun t : ℝ => (exists_nat_gt t).imp fun _ h => h.le)]
  have he (n : ℕ) : (volume : Measure ℝ).restrict (Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ)) =
      volume.restrict (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    apply Measure.restrict_congr_set
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ (n : ℝ) + 1 := by
      rw [ae_iff]
      simp only [not_not]
      change volume {((n : ℝ) + 1)} = 0
      exact measure_singleton _
    filter_upwards [hne] with t ht
    simp [le_iff_lt_or_eq, ht]
  simp_rw [he] at hpart
  have hz : Ioo (0 : ℝ) L ∩ Ioi 0 = Ioo 0 L := inter_eq_left.mpr fun _ h => h.1
  conv_lhs =>
    rw [← hz, ← Measure.restrict_restrict measurableSet_Ioo, hpart,
      Measure.restrict_sum _ measurableSet_Ioo]
  congr 1
  funext n
  rw [Measure.restrict_restrict measurableSet_Ioo, inter_comm]

private theorem map_coe_timeInterval (a b : ℝ≥0) :
    (lebNN.restrict (Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioc (a : ℝ) (b : ℝ)) := by
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  change (lebNN.restrict (((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (a : ℝ) (b : ℝ))).map _ = _
  rw [← e.restrict_map, lebNN, e.map_comap, NNReal.range_coe,
    Measure.restrict_restrict measurableSet_Ioc]
  congr 1
  exact inter_eq_left.mpr fun _ ht => a.coe_nonneg.trans ht.1.le

private theorem map_real_add_Ioc (a : ℝ) :
    (volume.restrict (Ioc 0 1)).map (fun r : ℝ => a + r) = volume.restrict (Ioc a (a + 1)) := by
  have h := measurePreserving_add_left (volume : Measure ℝ) a
  have he : Ioc (0 : ℝ) 1 = (fun r : ℝ => a + r) ⁻¹' Ioc a (a + 1) := by
    ext r
    simp
  rw [he, ← Measure.restrict_map h.measurable measurableSet_Ioc, h.map_eq]

private theorem map_time_slab (n : ℕ) :
    (lebNN.restrict (Ioc 0 1)).map (fun t : ℝ≥0 => (n : ℝ≥0) + t) =
      lebNN.restrict (Ioc (n : ℝ≥0) ((n + 1 : ℕ) : ℝ≥0)) := by
  let e : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  apply e.map_injective
  calc
    _ = ((lebNN.restrict (Ioc 0 1)).map ((↑) : ℝ≥0 → ℝ)).map (fun r : ℝ => n + r) := by
      rw [Measure.map_map e.measurable (by fun_prop), Measure.map_map (by fun_prop) e.measurable]
      rfl
    _ = _ := by
      rw [map_coe_timeInterval, map_coe_timeInterval]
      simpa using map_real_add_Ioc (n : ℝ)

private theorem map_offset_slab (n : ℕ) (L : ℝ) :
    ((volume.restrict (Ioo 0 1)).restrict ((fun r : ℝ => n + r) ⁻¹' Ioo 0 L)).map
        (fun r : ℝ => n + r) =
      volume.restrict (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) ∩ Ioo 0 L) := by
  have h := measurePreserving_add_left (volume : Measure ℝ) (n : ℝ)
  rw [← Measure.restrict_map h.measurable measurableSet_Ioo]
  have hloc : Ioo (0 : ℝ) 1 = (fun r : ℝ => n + r) ⁻¹' Ioo n (n + 1) := by
    ext r
    simp
  rw [hloc, ← Measure.restrict_map h.measurable measurableSet_Ioo, h.map_eq,
    Measure.restrict_restrict measurableSet_Ioo, inter_comm, Nat.cast_add, Nat.cast_one]

/-- The full time and strict-offset intensity, with the stick index retained. -/
noncomputable def coordinateIntensity (ℓ : ℕ → ℝ) : Measure (ℝ≥0 × (ℕ × ℝ)) :=
  Measure.sum fun k =>
    lebNN.prod ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k))))

/-- Restricting the full intensity gives the canonical horizon intensity. -/
theorem coordinateIntensity_restrict (ℓ : ℕ → ℝ) (T : ℝ≥0) :
    (coordinateIntensity ℓ).restrict {p | p.1 ∈ Ioc 0 T} = stickExhaustionIntensity T ℓ := by
  let _ : SigmaFinite lebNN := sigmaFinite_time
  have h : {p : ℝ≥0 × (ℕ × ℝ) | p.1 ∈ Ioc 0 T} = Ioc 0 T ×ˢ univ := by ext p; simp
  rw [h, coordinateIntensity, Measure.restrict_sum _ (measurableSet_Ioc.prod MeasurableSet.univ),
    stickExhaustionIntensity]
  congr 1
  funext k
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- Countable product tiling of the full coordinate intensity by translated local slabs. -/
theorem coordinateIntensity_eq_sum (ℓ : ℕ → ℝ) :
    coordinateIntensity ℓ = Measure.sum (fun q : ℕ × ℕ × ℕ =>
      (((lebNN.restrict (Ioc 0 1)).prod (volume.restrict (Ioo 0 1))).restrict
        (univ ×ˢ ((fun r : ℝ => q.2.2 + r) ⁻¹' Ioo 0 (ℓ q.1)))).map
          (fun p => ((q.2.1 : ℝ≥0) + p.1, q.1, (q.2.2 : ℝ) + p.2))) := by
  let I (q : ℕ × ℕ × ℕ) : Measure (ℝ≥0 × (ℕ × ℝ)) :=
    (((lebNN.restrict (Ioc 0 1)).prod (volume.restrict (Ioo 0 1))).restrict
      (univ ×ˢ ((fun r : ℝ => q.2.2 + r) ⁻¹' Ioo 0 (ℓ q.1)))).map
        (fun p => ((q.2.1 : ℝ≥0) + p.1, q.1, (q.2.2 : ℝ) + p.2))
  change coordinateIntensity ℓ = Measure.sum I
  rw [coordinateIntensity, ← Measure.sum_sum (fun k (q : ℕ × ℕ) => I (k, q))]
  congr 1
  funext k
  let V (n : ℕ) := volume.restrict (Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ) ∩ Ioo 0 (ℓ k))
  let _ (n : ℕ) : IsFiniteMeasure (V n) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioo])⟩
  rw [show volume.restrict (Ioo 0 (ℓ k)) = Measure.sum V from offset_partition _,
    Measure.prod_sum_right, time_partition, Measure.prod_sum]
  congr 1
  funext q
  let _ : SigmaFinite lebNN := sigmaFinite_time
  dsimp only [I, V]
  rw [← Measure.prod_restrict, Measure.restrict_univ, ← map_time_slab, ← map_offset_slab,
    Measure.dirac_prod, Measure.map_map measurable_prodMk_left (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  rfl

end BGW.Fragmentation.MarkedPoissonCuts
