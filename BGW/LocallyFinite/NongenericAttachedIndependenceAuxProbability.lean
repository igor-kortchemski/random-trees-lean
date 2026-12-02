/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxDecode
import all BGW.LocallyFinite.NongenericAttachedIndependenceAuxDecode
import all BGW.LocallyFinite.NongenericLocationAuxConcentration
import all BGW.LocallyFinite.NongenericLocationAuxWalkProbability
import BGW.Probability.TotalVariation.Bounds

/-!
Weak-law estimate for failure of the terminal-sum criterion used in attached-prefix decoding.
The increment weak law supplies the linear margin; singleton weights and the all-present TV
comparison control the decoded prefix against the independent all-present reference law.

-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedIndependence

open MeasureTheory Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
open BGW.Probability.WordStatistics

noncomputable section

variable {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ} {γ : ℝ}


private lemma tvDist_map_le_compl_of_good {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Y) [IsProbabilityMeasure Q] (f : Ω → Y) (hf : Measurable f)
    (S : Set Ω) (hS : MeasurableSet S)
    (hbound : ∀ A : Set Y, MeasurableSet A → (P.restrict S) (f ⁻¹' A) ≤ Q A) :
    tvDist (P.map f) Q ≤ 2 * P.real Sᶜ := by
  let M := P.map f
  let _ : IsProbabilityMeasure M := by
    dsimp [M]
    infer_instance
  have hupper (A : Set Y) (hA : MeasurableSet A) : M.real A ≤ Q.real A + P.real Sᶜ := by
    have hsplit := measureReal_inter_add_sdiff (μ := P) (s := f ⁻¹' A) hS
    dsimp only [M]
    have hgood : P.real (f ⁻¹' A ∩ S) ≤ Q.real A := by
      have hb := hbound A hA
      rw [Measure.restrict_apply (hf hA)] at hb
      exact ENNReal.toReal_mono (measure_ne_top Q A) hb
    have hbad : P.real (f ⁻¹' A \ S) ≤ P.real Sᶜ :=
      measureReal_mono (fun z hz => hz.2) (measure_ne_top _ _)
    rw [map_measureReal_apply hf hA]
    linarith
  apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob M Q (P.real Sᶜ)
  intro A hA
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hcompl := hupper Aᶜ hA.compl
    rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ] at hcompl
    change -(P.real Sᶜ) ≤ M.real A - Q.real A
    linarith
  · linarith [hupper A hA]


/-- The product increment mass of a prescribed finite-forest degree prefix is the forest weight. -/
lemma increment_degreePrefix [IsProbabilityMeasure μ] {m k : ℕ} (x : Fin k → PlaneTree)
    (hsize : PlaneForest.size (List.ofFn x) ≤ m) :
    (Measure.pi fun _ : Fin m => incrementLaw μ)
        {z | PlaneForest.degrees (List.ofFn x) <+: List.ofFn fun j => (z j + 1).toNat} =
      ∏ j, PlaneTree.weight (fun d => μ {d}) (x j) := by
  let ts := List.ofFn x
  let a := PlaneForest.degrees ts
  have ha : a.length ≤ m := by
    dsimp only [a]
    rw [degrees_length]
    exact hsize
  rw [← map_count_increments μ m, Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have hpre : (fun (ω : Fin m → ℕ) (i : Fin m) => (ω i : ℤ) - 1) ⁻¹'
      {z | a <+: List.ofFn fun j => (z j + 1).toNat} = {ω | a <+: List.ofFn ω} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Int.sub_add_cancel, Int.toNat_natCast]
  rw [hpre]
  have hcyl : {ω : Fin m → ℕ | a <+: List.ofFn ω} = Set.pi Set.univ
      (fun i : Fin m => if hi : i.val < a.length then {a[i.val]} else Set.univ) := by
    ext ω
    constructor
    · intro hω
      obtain ⟨b, hb⟩ := hω
      simp only [Set.mem_univ_pi]
      intro i
      by_cases hi : i.val < a.length
      · simp only [hi, dite_true, Set.mem_singleton_iff]
        have he := congrArg (fun l : List ℕ => l[i.val]?) hb
        rw [List.getElem?_append_left hi] at he
        have hw : a[i.val]? = some (ω i) := by
          simpa only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] using he
        exact Option.some.inj (hw.symm.trans (List.getElem?_eq_getElem hi))
      · simp [hi]
    · intro hω
      simp only [Set.mem_univ_pi] at hω
      refine ⟨(List.ofFn ω).drop a.length, ?_⟩
      have htake : (List.ofFn ω).take a.length = a := by
        apply List.ext_getElem?'
        intro i _
        by_cases hi : i < a.length
        · have him : i < m := lt_of_lt_of_le hi ha
          have hc := hω ⟨i, him⟩
          simp only [hi, dite_true, Set.mem_singleton_iff] at hc
          simp only [List.getElem?_take, hi, ite_true, List.getElem?_ofFn, him, dite_true]
          rw [List.getElem?_eq_getElem hi]
          exact congrArg some hc
        · have hn : a[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)
          simp only [List.getElem?_take, hi, ite_false, hn]
      calc
        a ++ (List.ofFn ω).drop a.length =
            (List.ofFn ω).take a.length ++ (List.ofFn ω).drop a.length :=
          congrArg (fun l => l ++ (List.ofFn ω).drop a.length) htake.symm
        _ = _ := List.take_append_drop _ _
  rw [hcyl, Measure.pi_pi]
  have he (i : Fin m) : μ (if hi : i.val < a.length then {a[i.val]} else Set.univ) =
      if hi : i.val < a.length then μ {a[i.val]} else 1 := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Fin.prod_univ_eq_prod_range
    (fun i => if hi : i < a.length then μ {a[i]} else 1) m]
  calc
    _ = ∏ i ∈ Finset.range a.length, if hi : i < a.length then μ {a[i]} else 1 :=
      (Finset.prod_subset (Finset.range_mono ha) (by
        intro i _ hi
        simp only [Finset.mem_range, not_lt] at hi
        simp [hi])).symm
    _ = ∏ i : Fin a.length, if hi : i.val < a.length then μ {a[i.val]} else 1 :=
      (Fin.prod_univ_eq_prod_range
        (fun i => if hi : i < a.length then μ {a[i]} else 1) a.length).symm
    _ = ∏ i : Fin a.length, μ {a[i.val]} := by
      apply Finset.prod_congr rfl
      intro i _
      simp only [i.isLt, dite_true]
    _ = (a.map (fun d => μ {d})).prod := by
      rw [← List.prod_ofFn]
      exact congrArg List.prod (List.ofFn_getElem_eq_map a (fun d => μ {d}))
    _ = _ := by
      simp only [a, ts, PlaneForest.degrees, List.map_flatten, List.prod_flatten,
        List.map_map, Function.comp_def, PlaneTree.weight]
      rw [List.map_ofFn]
      exact List.prod_ofFn (f := fun j : Fin k =>
        (List.map (fun d => μ {d}) (x j).degrees).prod)

/-- Failure of the terminal-sum criterion for the first `⌊γηn⌋₊` blocks has vanishing
probability. On the complementary event, residual capacity is at least the cutoff. -/
lemma tendsto_attachedDecodeGood [IsProbabilityMeasure μ]
    (h : IsNongenericLaw μ θ L) (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {z | ¬ attachedDecodeGood (⌊γ * η * (n : ℝ)⌋₊) z}) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  let δ := γ * (1 - η) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcenter := tendsto_iid_centered_sum h hγ hδ
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hcenter
  have hlarge : ∀ᶠ n : ℕ in atTop, γ < δ * (n : ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_gt_atTop γ
  filter_upwards [hlarge, eventually_gt_atTop 0] with n hn hn0
  apply measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  have hcut : (⌊γ * η * (n : ℝ)⌋₊ : ℝ) ≤ γ * η * (n : ℝ) := by
    exact_mod_cast Nat.floor_le (by positivity : 0 ≤ γ * η * (n : ℝ))
  have hmn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0.ne')]
    simp
  have hmargin : δ * (n : ℝ) < γ * ((n - 1 : ℕ) : ℝ) -
      (⌊γ * η * (n : ℝ)⌋₊ : ℝ) := by
    rw [hmn]
    dsimp [δ] at hn ⊢
    nlinarith
  have hsum : δ * (n : ℝ) < ∑ i, ((z i : ℝ) + γ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    change ¬ (List.ofFn z).sum ≤ -(⌊γ * η * (n : ℝ)⌋₊ : ℤ) at hz
    rw [List.sum_ofFn] at hz
    push Not at hz
    have hz' : -(⌊γ * η * (n : ℝ)⌋₊ : ℝ) < ∑ i, (z i : ℝ) := by exact_mod_cast hz
    linarith
  exact hsum.trans_le (le_abs_self _)

end

end BGW.LocallyFinite.NongenericAttachedIndependence
