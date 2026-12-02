/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxReversedRecords
public import BGW.LocallyFinite.NongenericHeightAuxWindows
public import BGW.LocallyFinite.NongenericHeightAuxFDDTransport

/-! Finite, disjoint windows for the residual height vector. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open BGW.Probability.RandomWalk
open scoped Topology

noncomputable section

private lemma walkPath_congr_prefix {ω η : ℕ → ℤ} {N n : ℕ}
    (h : ∀ i < N, ω i = η i) (hn : n ≤ N) :
    walkPath ω n = walkPath η n := by
  unfold walkPath
  exact Finset.sum_congr rfl fun i hi => h i ((Finset.mem_range.mp hi).trans_le hn)

lemma recordCount_congr_prefix {ω η : ℕ → ℤ} {N : ℕ}
    (h : ∀ i < N, ω i = η i) : recordCount ω N = recordCount η N := by
  classical
  unfold recordCount
  congr 1
  ext i
  have hiff (hi : i < N) : weakRecord ω (i + 1) ↔ weakRecord η (i + 1) := by
    unfold weakRecord
    rw [walkPath_congr_prefix h (by omega : i + 1 ≤ N)]
    exact forall_congr' fun j =>
      imp_congr_right fun hj => by rw [walkPath_congr_prefix h (by omega : j ≤ N)]
  constructor
  · intro hm
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hi, (hiff (Finset.mem_range.mp hi)).mp hr⟩
  · intro hm
    obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hi, (hiff (Finset.mem_range.mp hi)).mpr hr⟩

lemma lastWeakLadder_congr_prefix {ω η : ℕ → ℤ} {N : ℕ}
    (h : ∀ i < N, ω i = η i) : lastWeakLadder N ω = lastWeakLadder N η := by
  apply lastWeakLadder_eq_iff.mpr
  obtain ⟨hj, hrecord, hafter⟩ := (lastWeakLadder_mem N η).2
  refine ⟨hj, fun i hi => ?_, fun i hi hlt => ?_⟩
  · rw [walkPath_congr_prefix h (hi.trans hj), walkPath_congr_prefix h hj]
    exact hrecord i hi
  · rw [walkPath_congr_prefix h hi, walkPath_congr_prefix h hj]
    exact hafter i hi hlt

lemma recordCount_truncate (ω : ℕ → ℤ) {K n : ℕ} (hKn : K ≤ n)
    (h : ω ∉ lateWalk (K + 1)) : recordCount ω n = recordCount ω K := by
  rw [← fullRecordCount_eq_of_not_late ω K h]
  apply (fullRecordCount_eq_of_not_late ω n ?_).symm
  rintro ⟨j, hj, hw⟩
  exact h ⟨j, by omega, hw⟩

lemma lastWeakLadder_truncate (ω : ℕ → ℤ) {K n : ℕ} (hKn : K ≤ n)
    (h : ω ∉ lateWalk (K + 1)) : lastWeakLadder n ω = lastWeakLadder K ω := by
  apply lastWeakLadder_eq_iff.mpr
  obtain ⟨hj, hrecord, hafter⟩ := (lastWeakLadder_mem K ω).2
  refine ⟨hj.trans hKn, hrecord, fun i hi hlt => ?_⟩
  by_cases hi' : i ≤ K
  · exact hafter i hi' hlt
  · have hneg : walkPath ω i < 0 := lt_of_not_ge fun hc => h ⟨i, by omega, hc⟩
    exact hneg.trans_le (by simpa [walkPath] using hrecord 0 (Nat.zero_le _))

/-- Window lengths at the terminal position and at the interior observation indices. -/
def windowWidth {k : ℕ} (K₀ K₁ : ℕ) : Option (Fin k) → ℕ
  | none => K₀
  | some _ => K₁

/-- The reversed initial portion of the original residual word is read from an interval of
the reversed whole word. All subtraction is natural-number subtraction and saturates at zero. -/
def windowStart {k : ℕ} (time : Fin k → ℝ) (n r : ℕ) (j : Fin k) : ℕ :=
  n - 1 - (⌊(n : ℝ) * time j⌋₊ - r - 1)

/-- The length-`K` word beginning at position `a`. -/
def wordWindow (ω : ℕ → ℤ) (a : ℕ) {K : ℕ} : Fin K → ℤ := fun i => ω (a + i)

lemma wordWalk_wordWindow (ω : ℕ → ℤ) (a K i : ℕ) (hi : i < K) :
    wordWalk (List.ofFn (wordWindow ω a : Fin K → ℤ)) i = ω (a + i) := by
  have hi' : i < (List.ofFn (wordWindow ω a : Fin K → ℤ)).length := by simpa using hi
  simp only [wordWalk, List.getElem?_eq_getElem hi', List.getElem_ofFn, Option.getD_some,
    wordWindow]

/-- The selected windows use an initial terminal block and interior blocks. For strictly ordered
interior times, `eventual_windows_disjoint` guarantees that the interior blocks are disjoint
eventually. -/
def residualWindows {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ r : ℕ) (ω : ℕ → ℤ) :
    (i : Option (Fin k)) → Fin (windowWidth K₀ K₁ i) → ℤ
  | none => wordWindow ω 0
  | some j => wordWindow ω (windowStart time n (min r K₀) j)

/-- The terminal shift encoded by the initial window of a window family. -/
def readTerminalShift {k K₀ K₁ : ℕ}
    (x : (i : Option (Fin k)) → Fin (windowWidth K₀ K₁ i) → ℤ) : ℕ :=
  lastWeakLadder K₀ (wordWalk (List.ofFn (x none)))

/-- Height coordinates read from the initial and observation windows. -/
def readWindowHeights {k K₀ K₁ : ℕ}
    (x : (i : Option (Fin k)) → Fin (windowWidth K₀ K₁ i) → ℤ) : Fin k → ℕ :=
  fun j => 1 + recordCount (wordWalk (List.ofFn (x none))) K₀ +
    recordCount (wordWalk (List.ofFn (x (some j)))) K₁

lemma eventual_windows_disjoint {k : ℕ} {time : Fin k → ℝ}
    (ht₀ : ∀ j, 0 < time j) (ht₁ : ∀ j, time j < 1)
    (ht : StrictMono time) (K₀ K₁ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ K₀,
      (∀ j, K₀ ≤ windowStart time n r j ∧
        K₁ ≤ ⌊(n : ℝ) * time j⌋₊ - r - 1 ∧
        ⌊(n : ℝ) * time j⌋₊ - r - 1 ≤ n - 1) ∧
      (∀ i j, i < j → windowStart time n r j + K₁ ≤ windowStart time n r i) := by
  have hp (j : Fin k) : ∀ᶠ n : ℕ in atTop,
      ((K₀ + K₁ + 2 : ℕ) : ℝ) ≤ (n : ℝ) * time j ∧
        (n : ℝ) * time j + ((K₀ + 2 : ℕ) : ℝ) ≤ n := by
    have h₀ : Tendsto (fun n : ℕ => (n : ℝ) * time j) atTop atTop := by
      simpa only [mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop (ht₀ j)
    have h₁ : Tendsto (fun n : ℕ => (1 - time j) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr (ht₁ j))
    filter_upwards [h₀.eventually_ge_atTop ((K₀ + K₁ + 2 : ℕ) : ℝ),
      h₁.eventually_ge_atTop ((K₀ + 2 : ℕ) : ℝ)] with n ha hb
    exact ⟨ha, by linarith⟩
  have hgap (i j : Fin k) : ∀ᶠ n : ℕ in atTop, i < j →
      ((K₁ + 2 : ℕ) : ℝ) ≤ (n : ℝ) * (time j - time i) := by
    by_cases h : i < j
    · have hlin : Tendsto (fun n : ℕ => (time j - time i) * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr (ht h))
      exact (hlin.eventually_ge_atTop ((K₁ + 2 : ℕ) : ℝ)).mono
        (fun n hn _ => by simpa only [mul_comm] using hn)
    · exact Eventually.of_forall fun n hh => (h hh).elim
  filter_upwards [eventually_all.2 hp, eventually_all.2 fun i => eventually_all.2 (hgap i)]
    with n hn hdiff
  intro r hr
  have hb (j : Fin k) : ⌊(n : ℝ) * time j⌋₊ + K₀ + 2 ≤ n := by
    have hf := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ht₀ j).le)
    exact_mod_cast (show (⌊(n : ℝ) * time j⌋₊ : ℝ) + K₀ + 2 ≤ n by
      have h := (hn j).2
      push_cast at h
      linarith)
  have hl (j : Fin k) : K₀ + K₁ + 2 ≤ ⌊(n : ℝ) * time j⌋₊ := Nat.le_floor (hn j).1
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · dsimp [windowStart]
    have h₁ := hb j
    have h₂ := hl j
    omega
  · have hi := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) (ht₀ i).le)
    have hj := Nat.lt_floor_add_one ((n : ℝ) * time j)
    have hR := hdiff i j hij
    push_cast at hR
    have hg : ⌊(n : ℝ) * time i⌋₊ + K₁ ≤ ⌊(n : ℝ) * time j⌋₊ := by
      exact_mod_cast (show (⌊(n : ℝ) * time i⌋₊ : ℝ) + K₁ ≤ ⌊(n : ℝ) * time j⌋₊ by
        linarith)
    dsimp [windowStart]
    have hbi := hb i
    have hbj := hb j
    have hli := hl i
    have hlj := hl j
    omega

lemma residualWindows_law (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {k : ℕ} (time : Fin k → ℝ) (n K₀ K₁ : ℕ)
    (h : ∀ r ≤ K₀, (∀ j, K₀ ≤ windowStart time n r j) ∧
      (∀ i j, i < j → windowStart time n r j + K₁ ≤ windowStart time n r i)) :
    (Measure.infinitePi fun _ : ℕ => ν).map
      (fun ω => residualWindows time n K₀ K₁
        (readTerminalShift (residualWindows time n K₀ K₁ 0 ω)) ω) =
        Measure.pi fun i : Option (Fin k) =>
          Measure.pi fun _ : Fin (windowWidth K₀ K₁ i) => ν := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let W := residualWindows time n K₀ K₁
  apply map_select_window P _ readTerminalShift W (measurable_of_countable _)
  · intro r
    apply Measurable.of_eval
    intro i
    cases i
    · exact Measurable.of_eval fun _ => measurable_pi_apply _
    · exact Measurable.of_eval fun _ => measurable_pi_apply _
  · exact fun _ _ => rfl
  · intro r
    let s := min r K₀
    have hs := h s (min_le_right _ _)
    let ix : (i : Option (Fin k)) × Fin (windowWidth K₀ K₁ i) → ℕ
      | ⟨none, j⟩ => j.val
      | ⟨some i, j⟩ => windowStart time n s i + j.val
    have hix : Function.Injective ix := by
      rintro ⟨(_ | i), a⟩ ⟨(_ | j), b⟩ hEq
      · exact congrArg (fun z => Sigma.mk none z) (Fin.ext hEq)
      · have ha : a.val < K₀ := a.isLt
        have hh := hs.1 j
        change a.val = windowStart time n s j + b.val at hEq
        exfalso
        omega
      · have hb : b.val < K₀ := b.isLt
        have hh := hs.1 i
        change windowStart time n s i + a.val = b.val at hEq
        exfalso
        omega
      · change windowStart time n s i + a.val = windowStart time n s j + b.val at hEq
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hspan := hs.2 i j hij
          have hb : b.val < K₁ := b.isLt
          exfalso
          omega
        · exact congrArg (fun z => Sigma.mk (some i) z) (Fin.ext (by omega))
        · have hspan := hs.2 j i hji
          have ha : a.val < K₁ := a.isLt
          exfalso
          omega
    have he : W r = fun ω i j => ω (ix ⟨i, j⟩) := by
      funext ω i j
      cases i
      · change ω (0 + j.val) = ω j.val
        rw [Nat.zero_add]
      · rfl
    rw [he]
    exact disjoint_window_law ν _ ix hix

end

end BGW.LocallyFinite.NongenericHeight
