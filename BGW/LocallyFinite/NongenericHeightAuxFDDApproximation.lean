/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxFDDWindows
import BGW.Probability.TotalVariation.Bounds

/-! Error bounds for truncating the terminal and interior record windows. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open BGW.Probability.RandomWalk
open scoped Topology

noncomputable section

private def reversedWord (ω : ℕ → ℤ) (m : ℕ) : List ℤ :=
  List.ofFn fun j : Fin m => ω (j.rev : Fin m).val

private lemma reversedWord_read (ω : ℕ → ℤ) {m l i : ℕ} (hl : l ≤ m) (hi : i < l) :
    wordWalk ((reversedWord ω m).take l).reverse i = ω (m - l + i) := by
  have hlen : ((reversedWord ω m).take l).length = l := by
    simp [reversedWord, Nat.min_eq_left hl]
  have h : i < ((reversedWord ω m).take l).reverse.length := by
    rw [List.length_reverse, hlen]
    exact hi
  rw [wordWalk, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_reverse,
    List.getElem_take]
  simp only [reversedWord, List.getElem_ofFn, Fin.val_rev, List.length_take,
    List.length_ofFn, Nat.min_eq_left hl]
  congr 1
  omega

private lemma measureReal_preimage_error {Ω A : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (f g : Ω → A) (D : Set Ω)
    (h : ∀ ω ∉ D, f ω = g ω) (B : Set A) :
    |P.real (f ⁻¹' B) - P.real (g ⁻¹' B)| ≤ P.real D := by
  have hfg : f ⁻¹' B ⊆ g ⁻¹' B ∪ D := by
    intro ω hω
    by_cases hD : ω ∈ D
    · exact Or.inr hD
    · exact Or.inl (by simpa only [Set.mem_preimage, ← h ω hD] using hω)
  have hgf : g ⁻¹' B ⊆ f ⁻¹' B ∪ D := by
    intro ω hω
    by_cases hD : ω ∈ D
    · exact Or.inr hD
    · exact Or.inl (by simpa only [Set.mem_preimage, h ω hD] using hω)
  rw [abs_le]
  constructor
  · linarith [(measureReal_mono (μ := P) hgf).trans (measureReal_union_le _ _)]
  · linarith [(measureReal_mono (μ := P) hfg).trans (measureReal_union_le _ _)]

private def windowBad {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ : ℕ) : Set (ℕ → ℤ) :=
  lateWalk (K₀ + 1) ∪ ⋃ (r : Fin (K₀ + 1)) (j : Fin k),
    (fun (ω : ℕ → ℤ) i => ω (windowStart time n r j + i)) ⁻¹' lateWalk (K₁ + 1)

private lemma windowBad_bound (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ : ℕ) :
    let P := Measure.infinitePi fun _ : ℕ => ν
    P.real (windowBad time n K₀ K₁) ≤
      P.real (lateWalk (K₀ + 1)) + ((K₀ + 1 : ℕ) : ℝ) * k * P.real (lateWalk (K₁ + 1)) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let f (r : Fin (K₀ + 1)) (j : Fin k) (ω : ℕ → ℤ) (i : ℕ) :=
    ω (windowStart time n r j + i)
  have hm (r : Fin (K₀ + 1)) (j : Fin k) :
      P.real (f r j ⁻¹' lateWalk (K₁ + 1)) = P.real (lateWalk (K₁ + 1)) := by
    have hmap : P.map (f r j) = P :=
      Measure.map_infinitePi_infinitePi_of_inj (add_right_injective _)
    rw [← map_measureReal_apply (by fun_prop : Measurable (f r j))
      (measurableSet_lateWalk _), hmap]
  calc
    _ ≤ P.real (lateWalk (K₀ + 1)) +
        P.real (⋃ r, ⋃ j, f r j ⁻¹' lateWalk (K₁ + 1)) := measureReal_union_le _ _
    _ ≤ P.real (lateWalk (K₀ + 1)) +
        ∑ r : Fin (K₀ + 1), ∑ j : Fin k, P.real (f r j ⁻¹' lateWalk (K₁ + 1)) := by
      apply add_le_add le_rfl
      refine (measureReal_iUnion_fintype_le _).trans ?_
      exact Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ = _ := by
      simp only [hm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      rfl

private lemma output_eq_on_good_windows {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ : ℕ)
    (hKn : K₀ ≤ n - 1)
    (hsize : ∀ r ≤ K₀, ∀ j,
      K₁ ≤ ⌊(n : ℝ) * time j⌋₊ - r - 1 ∧ ⌊(n : ℝ) * time j⌋₊ - r - 1 ≤ n - 1)
    (ω : ℕ → ℤ) (hgood : ω ∉ windowBad time n K₀ K₁) :
    residualHeightVector time n (reversedWord ω (n - 1)) =
      readWindowHeights (residualWindows time n K₀ K₁
        (readTerminalShift (residualWindows time n K₀ K₁ 0 ω)) ω) := by
  let m := n - 1
  let z := reversedWord ω m
  have hz : z.length = m := by simp [z, reversedWord]
  let r := lastWeakLadder K₀ ω
  have hr : r ≤ K₀ := (lastWeakLadder_mem _ _).1
  have h0 : ω ∉ lateWalk (K₀ + 1) := fun hh => hgood (Or.inl hh)
  have hword (i : ℕ) (hi : i < m) : wordWalk z.reverse i = ω i := by
    have hread := reversedWord_read ω (l := m) (m := m) le_rfl hi
    have ht : (reversedWord ω m).take m = z := by
      change z.take m = z
      rw [← hz, List.take_length]
    simpa only [ht, Nat.sub_self, zero_add] using hread
  have hrz : terminalShift z = r := by
    rw [terminalShift_eq_lastWeakLadder, hz, lastWeakLadder_congr_prefix hword,
      lastWeakLadder_truncate ω hKn h0]
  have hrwindow : readTerminalShift (residualWindows time n K₀ K₁ 0 ω) = r := by
    change lastWeakLadder K₀ (wordWalk (List.ofFn (wordWindow ω 0 : Fin K₀ → ℤ))) =
      lastWeakLadder K₀ ω
    apply lastWeakLadder_congr_prefix (N := K₀)
    intro i hi
    simpa only [zero_add] using wordWalk_wordWindow ω 0 K₀ i hi
  have hzheight : wordHeight z z.length = recordCount ω K₀ := by
    rw [wordHeight_eq_reversed_recordCount z le_rfl, List.take_length, hz,
      recordCount_congr_prefix hword, recordCount_truncate ω hKn h0]
  funext j
  let l := ⌊(n : ℝ) * time j⌋₊ - r - 1
  let w (i : ℕ) := ω (windowStart time n r j + i)
  have hl := (hsize r hr j).2
  have hK := (hsize r hr j).1
  have h1 : w ∉ lateWalk (K₁ + 1) := by
    intro hw
    apply hgood
    exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩, Set.mem_iUnion.mpr ⟨j, hw⟩⟩)
  have hheight : wordHeight z l = recordCount w K₁ := by
    rw [wordHeight_eq_reversed_recordCount z (by rwa [hz])]
    have he : recordCount (wordWalk (z.take l).reverse) l = recordCount w l := by
      apply recordCount_congr_prefix
      intro i hi
      exact reversedWord_read ω hl hi
    rw [he, recordCount_truncate w hK h1]
  have hterm : recordCount (wordWalk (List.ofFn
      (wordWindow ω 0 : Fin K₀ → ℤ))) K₀ = recordCount ω K₀ := by
    apply recordCount_congr_prefix
    intro i hi
    simpa only [zero_add] using wordWalk_wordWindow ω 0 K₀ i hi
  have hint : recordCount (wordWalk (List.ofFn
      (wordWindow ω (windowStart time n r j) : Fin K₁ → ℤ))) K₁ = recordCount w K₁ :=
    recordCount_congr_prefix (wordWalk_wordWindow ω _ K₁)
  change 1 + wordHeight z z.length + wordHeight z (⌊(n : ℝ) * time j⌋₊ - terminalShift z - 1) =
    readWindowHeights (residualWindows time n K₀ K₁
      (readTerminalShift (residualWindows time n K₀ K₁ 0 ω)) ω) j
  rw [hrz, hzheight, hrwindow]
  simp only [readWindowHeights, residualWindows, min_eq_left hr]
  change 1 + recordCount ω K₀ + wordHeight z l =
    1 + recordCount (wordWalk (List.ofFn (wordWindow ω 0 : Fin K₀ → ℤ))) K₀ +
      recordCount (wordWalk (List.ofFn
        (wordWindow ω (windowStart time n r j) : Fin K₁ → ℤ))) K₁
  rw [hheight, hterm, hint]

private lemma iid_window_approximation (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ : ℕ) (hKn : K₀ ≤ n - 1)
    (h : ∀ r ≤ K₀,
      (∀ j, K₀ ≤ windowStart time n r j ∧
        K₁ ≤ ⌊(n : ℝ) * time j⌋₊ - r - 1 ∧
        ⌊(n : ℝ) * time j⌋₊ - r - 1 ≤ n - 1) ∧
      (∀ i j, i < j → windowStart time n r j + K₁ ≤ windowStart time n r i))
    (A : Set (Fin k → ℕ)) :
    let P := Measure.infinitePi fun _ : ℕ => ν
    let Q := (Measure.pi fun i : Option (Fin k) =>
      Measure.pi fun _ : Fin (windowWidth K₀ K₁ i) => ν).map readWindowHeights
    |(iidResidualHeightLaw ν time n).real A - Q.real A| ≤
      P.real (lateWalk (K₀ + 1)) + ((K₀ + 1 : ℕ) : ℝ) * k * P.real (lateWalk (K₁ + 1)) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let m := n - 1
  let R (ω : ℕ → ℤ) (j : Fin m) := ω (j.rev : Fin m).val
  have hR : P.map R = Measure.pi fun _ : Fin m => ν :=
    (Measure.map_infinitePi_infinitePi_of_inj
      (Fin.val_injective.comp Fin.rev_injective)).trans (Measure.infinitePi_eq_pi _)
  let W (ω : ℕ → ℤ) := residualWindows time n K₀ K₁
    (readTerminalShift (residualWindows time n K₀ K₁ 0 ω)) ω
  have hmW : Measurable W := by
    have hfixed (r : ℕ) : Measurable (residualWindows time n K₀ K₁ r) := by
      apply Measurable.of_eval
      intro i
      cases i <;> exact Measurable.of_eval fun _ => measurable_pi_apply _
    have hshift : Measurable fun ω => readTerminalShift (residualWindows time n K₀ K₁ 0 ω) :=
      (measurable_of_countable (readTerminalShift (k := k) (K₀ := K₀) (K₁ := K₁))).comp
        (hfixed 0)
    exact (measurable_from_prod_countable_right (f := fun x : ℕ × (ℕ → ℤ) =>
      residualWindows time n K₀ K₁ x.1 x.2) hfixed).comp (hshift.prodMk measurable_id)
  dsimp only
  rw [iidResidualHeightLaw, ← hR, Measure.map_map (measurable_of_countable _)
    (by fun_prop : Measurable R), ← residualWindows_law ν time n K₀ K₁
      (fun r hr => ⟨fun j => ((h r hr).1 j).1, (h r hr).2⟩),
    Measure.map_map (measurable_of_countable readWindowHeights) hmW,
    map_measureReal_apply ((measurable_of_countable _).comp (by fun_prop))
      MeasurableSet.of_discrete,
    map_measureReal_apply ((measurable_of_countable _).comp hmW) MeasurableSet.of_discrete]
  apply (measureReal_preimage_error P _ _ (windowBad time n K₀ K₁) ?_ A).trans
    (windowBad_bound ν time n K₀ K₁)
  intro ω hgood
  exact output_eq_on_good_windows time n K₀ K₁ hKn
    (fun r hr j => ((h r hr).1 j).2) ω hgood

/-- The independent geometric product, with the shared offset at the empty index. -/
def sharedRecordLaw (p : unitInterval) (k : ℕ) : Measure (Fin k → ℕ) :=
  (Measure.pi fun _ : Option (Fin k) => geometricMeasure p).map
    (fun e j => 1 + e none + e (some j))

local instance (p : unitInterval) (k : ℕ) : IsProbabilityMeasure (sharedRecordLaw p k) := by
  unfold sharedRecordLaw
  infer_instance

private lemma reference_window_error (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp : p ≠ 0) (hplim : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ)))
    (k K₀ K₁ : ℕ) (A : Set (Fin k → ℕ)) :
    let P := Measure.infinitePi fun _ : ℕ => ν
    let Q := (Measure.pi fun i : Option (Fin k) =>
      Measure.pi fun _ : Fin (windowWidth K₀ K₁ i) => ν).map readWindowHeights
    |Q.real A - (sharedRecordLaw p k).real A| ≤
      P.real (lateWalk (K₀ + 1)) + (k : ℝ) * P.real (lateWalk (K₁ + 1)) := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => ν
  let R := Measure.pi fun _ : Option (Fin k) => P
  let w : Option (Fin k) → ℕ := windowWidth K₀ K₁
  let F (ω : Option (Fin k) → ℕ → ℤ) (i : Option (Fin k)) : Fin (w i) → ℤ :=
    wordWindow (ω i) 0
  let G (ω : Option (Fin k) → ℕ → ℤ) (i : Option (Fin k)) := fullRecordCount (ω i)
  let H (x : Option (Fin k) → ℕ) (j : Fin k) := 1 + x none + x (some j)
  have hF (i : Option (Fin k)) :
      P.map (fun ω : ℕ → ℤ => (wordWindow ω 0 : Fin (w i) → ℤ)) =
        Measure.pi fun _ : Fin (w i) => ν := by
    change P.map (fun (ω : ℕ → ℤ) (j : Fin (w i)) => ω (0 + j.val)) = _
    simp only [zero_add]
    exact (Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective).trans
      (Measure.infinitePi_eq_pi _)
  have hf : R.map F = Measure.pi fun i => Measure.pi fun _ : Fin (w i) => ν := by
    rw [show R.map F = Measure.pi fun i => P.map (fun ω => wordWindow ω 0) from
      Measure.pi_map_pi (fun i => (Measurable.of_eval fun j : Fin (w i) =>
        (measurable_pi_apply (0 + j.val))).aemeasurable)]
    simp only [hF]
  have hg : R.map G = Measure.pi fun _ : Option (Fin k) => geometricMeasure p := by
    rw [show R.map G = Measure.pi fun _ : Option (Fin k) => P.map fullRecordCount from
      Measure.pi_map_pi (fun _ => measurable_fullRecordCount.aemeasurable),
      fullRecordCount_law ν hi hm p hp hplim]
  have hmF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact Measurable.of_eval fun j => (measurable_pi_apply _).comp (measurable_pi_apply i)
  have hmG : Measurable G :=
    Measurable.of_eval fun i => measurable_fullRecordCount.comp (measurable_pi_apply i)
  let B (i : Option (Fin k)) :=
    (fun ω : Option (Fin k) → ℕ → ℤ => ω i) ⁻¹' lateWalk (w i + 1)
  let D := ⋃ i, B i
  have hD : R.real D ≤ P.real (lateWalk (K₀ + 1)) + (k : ℝ) * P.real (lateWalk (K₁ + 1)) := by
    have hB (i : Option (Fin k)) : R.real (B i) = P.real (lateWalk (w i + 1)) := by
      dsimp only [B]
      rw [← map_measureReal_apply (measurable_pi_apply i) (measurableSet_lateWalk _),
        show R.map (fun ω => ω i) = P from (measurePreserving_eval _ i).map_eq]
    apply (measureReal_iUnion_fintype_le B).trans
    simp only [hB, univ_option, Finset.sum_insertNone, windowWidth, w,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_rfl
  dsimp only
  rw [← hf, sharedRecordLaw, ← hg, Measure.map_map (measurable_of_countable _) hmF,
    Measure.map_map (measurable_of_countable _) hmG,
    map_measureReal_apply ((measurable_of_countable _).comp hmF) MeasurableSet.of_discrete,
    map_measureReal_apply ((measurable_of_countable _).comp hmG) MeasurableSet.of_discrete]
  exact (measureReal_preimage_error R (readWindowHeights ∘ F) (H ∘ G) D
    (fun ω hω => by
      have he (i : Option (Fin k)) :
          recordCount (wordWalk (List.ofFn (F ω i))) (w i) = fullRecordCount (ω i) := by
        have hb : ω i ∉ lateWalk (w i + 1) := fun hb => hω (Set.mem_iUnion.mpr ⟨i, hb⟩)
        rw [fullRecordCount_eq_of_not_late _ _ hb]
        apply recordCount_congr_prefix
        intro j hj
        simpa only [F, zero_add] using wordWalk_wordWindow (ω i) 0 (w i) j hj
      funext j
      change 1 + recordCount (wordWalk (List.ofFn (F ω none))) (w none) +
          recordCount (wordWalk (List.ofFn (F ω (some j)))) (w (some j)) =
        1 + fullRecordCount (ω none) + fullRecordCount (ω (some j))
      rw [he none, he (some j)]) A).trans hD

lemma iid_residualHeight_tv_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp : p ≠ 0) (hplim : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ)))
    {k : ℕ} {time : Fin k → ℝ}
    (ht₀ : ∀ j, 0 < time j) (ht₁ : ∀ j, time j < 1) (ht : StrictMono time) :
    Tendsto (fun n => tvDist (iidResidualHeightLaw ν time n) (sharedRecordLaw p k))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun x hx => Eventually.of_forall fun _ => hx.trans_le tvDist_nonneg, ?_⟩
  intro ε hε
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hlate := (lateWalk_tendsto ν hi hm).comp (tendsto_add_atTop_nat 1)
  obtain ⟨K₀, hK₀⟩ := (hlate.eventually_lt_const (show 0 < ε / 16 by positivity)).exists
  -- The interior error is summed over the bounded set of possible terminal shifts.
  let c : ℝ := ((K₀ + 1 : ℕ) : ℝ) * k + k
  have hc : 0 < c + 1 := by dsimp [c]; positivity
  obtain ⟨K₁, hK₁⟩ := (hlate.eventually_lt_const
    (show 0 < ε / (8 * (c + 1)) by positivity)).exists
  filter_upwards [eventual_windows_disjoint ht₀ ht₁ ht K₀ K₁, eventually_ge_atTop (K₀ + 1)]
    with n hwin hn
  let Q := (Measure.pi fun i : Option (Fin k) =>
    Measure.pi fun _ : Fin (windowWidth K₀ K₁ i) => ν).map readWindowHeights
  let _ : IsFiniteMeasure (iidResidualHeightLaw ν time n) := by
    unfold iidResidualHeightLaw
    infer_instance
  have hbound : tvDist (iidResidualHeightLaw ν time n) (sharedRecordLaw p k) ≤
      2 * (2 * P.real (lateWalk (K₀ + 1)) + c * P.real (lateWalk (K₁ + 1))) := by
    apply BGW.Probability.TotalVariation.tvDist_le_of_forall_set
    intro A _
    have hA := iid_window_approximation ν time n K₀ K₁ (by omega) hwin A
    have hB := reference_window_error ν hi hm p hp hplim k K₀ K₁ A
    have htriangle := abs_sub_le ((iidResidualHeightLaw ν time n).real A)
      (Q.real A) ((sharedRecordLaw p k).real A)
    apply htriangle.trans
    dsimp [P, Q, c] at hA hB ⊢
    linarith
  have h₀ : P.real (lateWalk (K₀ + 1)) < ε / 16 := hK₀
  have h₁ : (c + 1) * P.real (lateWalk (K₁ + 1)) < ε / 8 := by
    have hK₁' : P.real (lateWalk (K₁ + 1)) < ε / (8 * (c + 1)) := hK₁
    have hK₁'' := mul_lt_mul_of_pos_right hK₁' hc
    have he : ε / (8 * (c + 1)) * (c + 1) = ε / 8 := by
      field_simp
    linarith
  exact hbound.trans_lt (by linarith [measureReal_nonneg (μ := P) (s := lateWalk (K₁ + 1))])

end

end BGW.LocallyFinite.NongenericHeight
