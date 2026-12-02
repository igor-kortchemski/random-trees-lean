/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxWalk
public import BGW.LocallyFinite.NongenericHeightAuxRecords
public import BGW.Probability.RandomWalk.WienerHopf

/-! The fixed interior indices lie inside the selected fringe with high probability. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory BGW.PlaneTree
open BGW.Probability.WordStatistics BGW.Probability.RandomWalk
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)
open scoped Topology

lemma interior_index_tendsto_fringe {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) {k : ℕ} {time : Fin k → ℝ}
    (ht₀ : ∀ j, 0 < time j) (ht₁ : ∀ j, time j < 1) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => ¬ ∀ j,
        firstMaxIndex t.degrees < ⌊(n : ℝ) * time j⌋₊ ∧
          ⌊(n : ℝ) * time j⌋₊ < firstMaxIndex t.degrees + t.maxDegreeFringe.size))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le measureReal_nonneg, ?_⟩
  intro ε hε
  obtain ⟨K, hK⟩ := outside_fringe_eventually_small h (show 0 < ε / 2 by positivity)
  have hind (j : Fin k) : ∀ᶠ n : ℕ in atTop,
      (K : ℝ) ≤ (n : ℝ) * time j ∧ (n : ℝ) * time j + K ≤ n := by
    have h₀ : Tendsto (fun n : ℕ => (n : ℝ) * time j) atTop atTop :=
      by
        simpa only [mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop (ht₀ j)
    have h₁ : Tendsto (fun n : ℕ => (1 - time j) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr (ht₁ j))
    filter_upwards [h₀.eventually_ge_atTop (K : ℝ), h₁.eventually_ge_atTop (K : ℝ)]
      with n hn hn'
    exact ⟨hn, by linarith⟩
  filter_upwards [hK, eventually_all.2 hind] with n hn hind
  let A : Set Tree := finiteTreeEvent fun t => K ≤ t.size - t.maxDegreeFringe.size
  let B : Set Tree := finiteTreeEvent fun t => ¬ ∀ j,
    firstMaxIndex t.degrees < ⌊(n : ℝ) * time j⌋₊ ∧
      ⌊(n : ℝ) * time j⌋₊ < firstMaxIndex t.degrees + t.maxDegreeFringe.size
  have hsub : sizeEvent n ∩ B ⊆ A := by
    rintro _ ⟨hsize, t, rfl, ht⟩
    refine ⟨t, rfl, ?_⟩
    by_contra hcut
    apply ht
    intro j
    have hs := (toLocallyFinite_mem_sizeEvent_iff t n).mp hsize
    have hfr := fringe_end_le_size t.maxDegreeVertex_eq_getElem?_firstMaxIndex
      t.fringe_maxDegreeVertex
    have hfloor := Nat.le_floor (hind j).1
    have hfloor' := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ht₀ j).le)
    have hle : ⌊(n : ℝ) * time j⌋₊ + K ≤ n := by
      exact_mod_cast (show (⌊(n : ℝ) * time j⌋₊ : ℝ) + K ≤ n by
        linarith [(hind j).2])
    omega
  have hmono : ((bienaymeLaw μ)[|sizeEvent n]) B ≤ ((bienaymeLaw μ)[|sizeEvent n]) A := by
    simp only [ProbabilityTheory.cond_apply (measurableSet_sizeEvent n)]
    exact mul_le_mul_of_nonneg_left
      (measure_mono (Set.subset_inter Set.inter_subset_left hsub)) zero_le
  exact (ENNReal.toReal_mono (measure_ne_top _ _) hmono).trans_lt
    (hn.trans_lt (by linarith))

/-- All reversed prefixes of positive length have a negative sum. -/
private def strictReversed (ds : List ℤ) : Prop :=
  ∀ j < ds.length, wordSum ds.reverse (j + 1) < 0

/-- The identity holds for every `i` because `take` and `drop` saturate; `_hi` is kept for the
existing callers. -/
lemma wordSum_reverse (ds : List ℤ) (i : ℕ) (_hi : i ≤ ds.length) :
    wordSum ds.reverse i = wordSum ds ds.length - wordSum ds (ds.length - i) := by
  have he : ds = ds.take (ds.length - i) ++ ds.drop (ds.length - i) :=
    (List.take_append_drop _ _).symm
  simp only [wordSum, List.take_length, List.take_reverse, List.sum_reverse]
  have hs := congrArg List.sum he
  rw [List.sum_append] at hs
  omega

private lemma strictReversed_residual_iff (t : PlaneTree) :
    strictReversed (residualSteps t.degrees) ↔ firstMaxIndex t.degrees = 0 := by
  let i := firstMaxIndex t.degrees
  let ds := residualSteps t.degrees
  let b := t.size - (i + 1)
  obtain ⟨hlen, hmin, hstrict⟩ := residual_first_min t
  change ds.length = t.size - 1 at hlen
  have hi : i < t.size := by
    have hj := (List.getElem?_eq_some_iff.mp t.maxDegreeVertex_eq_getElem?_firstMaxIndex).1
    rwa [length_vertices] at hj
  have hcut : b + i = ds.length := by dsimp [b]; omega
  change strictReversed ds ↔ i = 0
  constructor
  · intro h
    by_contra hn
    have hi0 : 0 < i := Nat.pos_of_ne_zero hn
    have htest := h (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi0, wordSum_reverse ds i (by omega),
      show ds.length - i = b by omega] at htest
    have h := hmin ds.length le_rfl
    change wordSum ds b ≤ wordSum ds ds.length at h
    omega
  · intro hz j hj
    have hb : b = ds.length := by omega
    have hp : ds.length - (j + 1) < b := by rw [hb]; omega
    have hlt := hstrict _ hp
    change wordSum ds b < wordSum ds (ds.length - (j + 1)) at hlt
    rw [wordSum_reverse ds _ (by omega)]
    rw [hb] at hlt
    omega

private lemma iid_strictReversed_mass (ν : Measure ℤ) [IsProbabilityMeasure ν] (m : ℕ) :
    (Measure.pi fun _ : Fin m => ν).real
      (List.ofFn ⁻¹' {ds | strictReversed ds}) = weakLadderTail ν m := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let R (ω : ℕ → ℤ) (i : Fin m) := ω (i.rev : Fin m).val
  have hmap : P.map R = Measure.pi fun _ : Fin m => ν :=
    (Measure.map_infinitePi_infinitePi_of_inj
      (Fin.val_injective.comp Fin.rev_injective)).trans (Measure.infinitePi_eq_pi _)
  have hrev (ω : ℕ → ℤ) :
      (List.ofFn (R ω)).reverse = List.ofFn (fun i : Fin m => ω i.val) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    have hi : i < m := by simpa using h₂
    simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, R, Fin.val_rev]
    congr 1
    omega
  have htake (ω : ℕ → ℤ) (j : ℕ) (hj : j ≤ m) :
      (List.ofFn fun i : Fin m => ω i.val).take j = List.ofFn (fun i : Fin j => ω i.val) := by
    apply List.ext_getElem (by simp [Nat.min_eq_left hj])
    intro i h₁ h₂
    simp only [List.getElem_take, List.getElem_ofFn]
  rw [← hmap, map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete, weakLadderTail]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, strictReversed, List.length_ofFn, hrev]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  rw [wordSum, htake ω _ (Nat.succ_le_iff.mpr hj), List.sum_ofFn, walkPath,
    Fin.sum_univ_eq_sum_range]

/-- The no-weak-return probability is the deficit of the offspring mean. -/
lemma weakLadderTail_atTop {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}
    (h : IsNongenericLaw μ θ L) {p : ℝ} (hp : ∫ k, (k : ℝ) ∂μ = 1 - p) :
    Tendsto (weakLadderTail (incrementLaw μ)) atTop (𝓝 p) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  let A : Set (List ℤ) := {ds | strictReversed ds}
  have hT := nongeneric_firstMaxIndex_limit h hp 0
  have hsize : BGW.StableTrees.Attraction.sizeGeEvent 1 = Set.univ := by
    ext T
    simp only [Set.mem_univ, iff_true]
    by_cases hT : FiniteVertices T
    · obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT
      exact (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t _).mpr t.size_pos
    · exact Or.inl hT
  rw [hsize, probReal_univ, mul_one] at hT
  have hdiff := residual_event_tendsto_difference h (fun _ => A)
  have hdiff' : Tendsto (fun n : ℕ =>
      ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t => firstMaxIndex t.degrees = 0) -
      weakLadderTail (incrementLaw μ) (n - 1)) atTop (𝓝 0) := by
    simpa only [A, Set.mem_ofPred_eq, strictReversed_residual_iff, iid_strictReversed_mass]
      using hdiff
  have hlim := (hT.sub hdiff').comp (tendsto_add_atTop_nat 1)
  simp only [sub_sub_cancel, sub_zero] at hlim
  change Tendsto (fun n : ℕ => weakLadderTail (incrementLaw μ) (n + 1 - 1))
    atTop (𝓝 p) at hlim
  simpa only [Nat.add_sub_cancel] using hlim

end BGW.LocallyFinite.NongenericHeight
