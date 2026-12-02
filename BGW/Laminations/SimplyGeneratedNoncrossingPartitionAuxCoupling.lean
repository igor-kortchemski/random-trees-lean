/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.ConditionedDissection
public import BGW.Laminations.SimplyGeneratedNoncrossingPartitionAuxClock

/-!
# Coupling the plane-tree walks with their limit

On each fixed-size slice, the prefixes of a rescaled step path recover the
tree. This yields a measurable lift of the coupled walk samples.
-/

namespace BGW.Laminations.SimplyGeneratedNoncrossingPartition

open Filter MeasureTheory ProbabilityTheory Topology BGW.Skorokhod

private theorem stepPath_injective_at_size {n : ℕ} {B : ℝ} (hB : B ≠ 0) :
    Function.Injective (fun t : {t : PlaneTree // t.size = n} => stepPath t.val.increments B) := by
  intro t s h
  change stepPath t.val.increments B = stepPath s.val.increments B at h
  have ht : t.val.increments.length = n := t.val.length_increments.trans t.property
  have hs : s.val.increments.length = n := s.val.length_increments.trans s.property
  have hp (i : ℕ) (hi : i ≤ n) :
      (t.val.increments.take i).sum = (s.val.increments.take i).sum := by
    let a := gridTime t.val.increments i (by rwa [ht])
    let b := gridTime s.val.increments i (by rwa [hs])
    have htime : a = b := by
      apply Subtype.ext
      change (i : ℝ) / t.val.increments.length = (i : ℝ) / s.val.increments.length
      rw [ht, hs]
    have hEq : ((t.val.increments.take i).sum : ℝ) / B =
        ((s.val.increments.take i).sum : ℝ) / B := by
      calc
        _ = stepPath t.val.increments B a := (stepPath_gridTime _ _
          (tree_length_pos t.val.isTreeExcursion_increments) _).symm
        _ = stepPath s.val.increments B b := by rw [← htime, ← h]
        _ = _ := stepPath_gridTime _ _ (tree_length_pos s.val.isTreeExcursion_increments) _
    field_simp [hB] at hEq
    exact_mod_cast hEq
  apply Subtype.ext
  apply PlaneTree.increments_injective
  apply List.ext_getElem (ht.trans hs.symm)
  intro i hi hj
  have hin : i < n := by rwa [ht] at hi
  have hb := hp i hin.le
  have he := hp (i + 1) hin
  rw [List.sum_take_succ _ _ hi, List.sum_take_succ _ _ hj, hb] at he
  exact add_left_cancel he

/-- A coupling of the observed paths lifts to plane trees when each marginal has fixed size. -/
public theorem exists_supported_walk_coupling
    [MeasurableSpace PlaneTree] [DiscreteMeasurableSpace PlaneTree]
    (P : ℕ → ProbabilityMeasure PlaneTree) (Q : ProbabilityMeasure (D 1 ℝ))
    (q : ℕ → ℕ) (B : ℕ → ℝ) (hB : ∀ n, B n ≠ 0)
    (hsize : ∀ n, ∀ᵐ t ∂(P n : Measure PlaneTree), t.size = q n)
    (hlim : Tendsto (fun n => (P n).map (fun t => stepPath t.increments (B n))) atTop (𝓝 Q)) :
    ∃ (T : ℕ → unitInterval → PlaneTree) (Z : unitInterval → D 1 ℝ),
      (∀ k, Measurable (T k)) ∧ Measurable Z ∧
      (∀ k, Measure.map (T k) (volume : Measure unitInterval) = (P k : Measure PlaneTree)) ∧
      Measure.map Z (volume : Measure unitInterval) = (Q : Measure (D 1 ℝ)) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ k, (T k ω).size = q k) ∧
        Tendsto (fun k => stepPath (T k ω).increments (B k)) atTop (𝓝 (Z ω))) := by
  let f n := fun t : PlaneTree => stepPath t.increments (B n)
  have hf n : Measurable (f n) := measurable_of_countable _
  have hinv n : ∃ g : D 1 ℝ → PlaneTree, Measurable g ∧
      ∀ t : PlaneTree, t.size = q n → g (f n t) = t := by
    let e := fun t : {t : PlaneTree // t.size = q n} => f n t.val
    have he : MeasurableEmbedding e :=
      ⟨stepPath_injective_at_size (hB n), (hf n).comp measurable_subtype_coe,
        fun s _ => (s.to_countable.image e).measurableSet⟩
    obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_subtype_coe
      (fun _ => ⟨PlaneTree.leaf⟩)
    exact ⟨g, hg, fun t ht => congrFun hge ⟨t, ht⟩⟩
  choose g hg hgf using hinv
  obtain ⟨X, Z, hX, hZ, hXlaw, hZlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  let T n := g n ∘ X n
  have hT n : Measurable (T n) := (hg n).comp (hX n)
  have hTlaw n : Measure.map (T n) (volume : Measure unitInterval) = (P n : Measure PlaneTree) := by
    rw [← Measure.map_map (hg n) (hX n), hXlaw n, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hg n) (hf n)]
    have hid : (P n : Measure PlaneTree).map id = (P n : Measure PlaneTree) := Measure.map_id
    conv_rhs => rw [← hid]
    apply Measure.map_congr
    filter_upwards [hsize n] with t ht
    exact hgf n t ht
  have hs : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k, (T k ω).size = q k := by
    rw [ae_all_iff]
    intro n
    apply ae_of_ae_map (hT n).aemeasurable (p := fun t => t.size = q n)
    rw [hTlaw n]
    exact hsize n
  have hx : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ n, X n ω = f n (T n ω) := by
    rw [ae_all_iff]
    intro n
    apply ae_of_ae_map (hX n).aemeasurable (p := fun x => x = f n (g n x))
    rw [hXlaw n, ProbabilityMeasure.toMeasure_map]
    change ∀ᵐ y ∂(P n : Measure PlaneTree).map (f n), id y = (f n ∘ g n) y
    rw [ae_map_iff (hf n).aemeasurable (measurableSet_eq_fun measurable_id ((hf n).comp (hg n)))]
    filter_upwards [hsize n] with t ht
    simp [hgf n t ht]
  refine ⟨T, Z, hT, hZ, hTlaw, hZlaw, ?_⟩
  filter_upwards [hs, hx, hconv] with ω hsω hxω hconvω
  exact ⟨hsω, hconvω.congr hxω⟩

end BGW.Laminations.SimplyGeneratedNoncrossingPartition
