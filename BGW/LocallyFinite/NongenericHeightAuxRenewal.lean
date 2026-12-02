/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxFDDEntry
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Independence.InfinitePi

/-! The zero-based geometric count of positive weak records of a subcritical walk. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory
open BGW.Probability.RandomWalk BGW.Probability.WordStatistics
open scoped Topology ENNReal

noncomputable section

/-- A positive time is a weak ascending record if its value attains the running maximum.
`weakRecord ω 0` holds for every `ω`. -/
def weakRecord (ω : ℕ → ℤ) (n : ℕ) : Prop :=
  ∀ j ≤ n, walkPath ω j ≤ walkPath ω n

/-- Count positive weak ascending records through time n, starting at time one and excluding
time zero. -/
def recordCount (ω : ℕ → ℤ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun i => weakRecord ω (i + 1)).card

private def manyRecords (r : ℕ) : Set (ℕ → ℤ) := {ω | ∃ n, r ≤ recordCount ω n}

private def firstWeak (j : ℕ) : Set (ℕ → ℤ) :=
  {ω | 0 ≤ walkPath ω (j + 1) ∧ ∀ k < j, walkPath ω (k + 1) < 0}

private def shiftWalk (j : ℕ) (ω : ℕ → ℤ) : ℕ → ℤ := fun i => ω (j + i)

private lemma walkPath_shiftWalk (ω : ℕ → ℤ) (j n : ℕ) :
    walkPath ω (j + n) = walkPath ω j + walkPath (shiftWalk j ω) n := by
  simp only [walkPath, Finset.sum_range_add, shiftWalk]

private lemma recordCount_mono (ω : ℕ → ℤ) : Monotone (recordCount ω) := by
  classical
  intro a b hab
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.range_mono hab)

private lemma weakRecord_shiftWalk {ω : ℕ → ℤ} {j : ℕ} (h : ω ∈ firstWeak j) (n : ℕ) :
    weakRecord ω (j + 1 + n) ↔ weakRecord (shiftWalk (j + 1) ω) n := by
  have hnonneg : ∀ k ≤ j + 1, walkPath ω k ≤ walkPath ω (j + 1) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact le_rfl
    · cases k with
      | zero => simpa [walkPath] using h.1
      | succ k => exact (h.2 k (by omega)).le.trans h.1
  constructor
  · intro hw l hl
    have hh := hw (j + 1 + l) (by omega)
    rw [walkPath_shiftWalk ω (j + 1) l, walkPath_shiftWalk ω (j + 1) n] at hh
    omega
  · intro hw l hl
    by_cases hj : l < j + 1
    · have hh := hw 0 (Nat.zero_le n)
      rw [show walkPath (shiftWalk (j + 1) ω) 0 = 0 by simp [walkPath]] at hh
      rw [walkPath_shiftWalk]
      linarith only [hnonneg l hj.le, hh]
    · have hh := hw (l - (j + 1)) (by omega)
      rw [show l = j + 1 + (l - (j + 1)) by omega,
        walkPath_shiftWalk ω (j + 1) (l - (j + 1)), walkPath_shiftWalk ω (j + 1) n]
      omega

private lemma recordCount_firstWeak {ω : ℕ → ℤ} {j : ℕ} (h : ω ∈ firstWeak j) (n : ℕ) :
    recordCount ω (j + 1 + n) = 1 + recordCount (shiftWalk (j + 1) ω) n := by
  classical
  let A := (Finset.range (j + 1 + n)).filter fun k => weakRecord ω (k + 1)
  let B := (Finset.range n).filter fun k =>
    weakRecord (shiftWalk (j + 1) ω) (k + 1)
  let e : ℕ ↪ ℕ := ⟨fun k => j + 1 + k, by
    intro a b h
    change j + 1 + a = j + 1 + b at h
    omega⟩
  have he : A = insert j (B.map e) := by
    ext k
    simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_map,
      e]
    constructor
    · rintro ⟨hk, hw⟩
      rcases lt_trichotomy k j with hlt | rfl | hj
      · have hh := hw 0 (Nat.zero_le _)
        simp only [walkPath, Finset.range_zero, Finset.sum_empty] at hh
        exact ((h.2 k hlt).not_ge hh).elim
      · exact Or.inl rfl
      · refine Or.inr ⟨k - (j + 1), ⟨by omega, ?_⟩, ?_⟩
        · apply (weakRecord_shiftWalk h _).mp
          rwa [show j + 1 + (k - (j + 1) + 1) = k + 1 by omega]
        · change j + 1 + (k - (j + 1)) = k
          omega
    · rintro (rfl | ⟨l, ⟨hl, hw⟩, rfl⟩)
      · refine ⟨by omega, ?_⟩
        exact (weakRecord_shiftWalk h 0).2 (by
          intro k hk
          rw [Nat.eq_zero_of_le_zero hk])
      · change (j + 1 + l < j + 1 + n) ∧ weakRecord ω (j + 1 + l + 1)
        refine ⟨by omega, ?_⟩
        rw [show j + 1 + l + 1 = j + 1 + (l + 1) by omega]
        exact (weakRecord_shiftWalk h _).2 hw
  have hj : j ∉ B.map e := by
    intro hj
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp hj
    change j + 1 + k = j at hk
    omega
  change A.card = 1 + B.card
  rw [he, Finset.card_insert_of_notMem hj, Finset.card_map, add_comm]

private lemma manyRecords_succ (r : ℕ) :
    manyRecords (r + 1) = ⋃ j : ℕ, firstWeak j ∩ shiftWalk (j + 1) ⁻¹' manyRecords r := by
  classical
  ext ω
  constructor
  · rintro ⟨n, hn⟩
    have hn' : ((Finset.range n).filter fun k => weakRecord ω (k + 1)).Nonempty := by
      apply Finset.card_pos.mp
      change 0 < recordCount ω n
      omega
    obtain ⟨k, hk⟩ := hn'
    have hex : ∃ j : ℕ, 0 ≤ walkPath ω (j + 1) := by
      have h := (Finset.mem_filter.mp hk).2 0 (Nat.zero_le _)
      exact ⟨k, by simpa [walkPath] using h⟩
    let j := Nat.find hex
    have hj : ω ∈ firstWeak j := by
      refine ⟨Nat.find_spec hex, fun k hk => ?_⟩
      exact lt_of_not_ge (Nat.find_min hex hk)
    have hjn : j + 1 ≤ n := by
      have hjk : j ≤ k := Nat.find_min' hex (by
        simpa [walkPath] using (Finset.mem_filter.mp hk).2 0 (Nat.zero_le _))
      have hkn := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      omega
    refine Set.mem_iUnion.mpr ⟨j, hj, n - (j + 1), ?_⟩
    have he := recordCount_firstWeak hj (n - (j + 1))
    rw [Nat.add_sub_of_le hjn] at he
    omega
  · intro h
    obtain ⟨j, hj, n, hn⟩ := Set.mem_iUnion.mp h
    refine ⟨j + 1 + n, ?_⟩
    rw [recordCount_firstWeak hj n]
    omega

private lemma measurableSet_firstWeak (j : ℕ) : MeasurableSet (firstWeak j) := by
  change MeasurableSet ({ω | 0 ≤ walkPath ω (j + 1)} ∩
    {ω | ∀ k < j, walkPath ω (k + 1) < 0})
  exact (measurableSet_le measurable_const (measurable_walkPath _)).inter
    (measurableSet_weakLadderTail _)

private lemma measurable_shiftWalk (j : ℕ) : Measurable (shiftWalk j) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private lemma measurableSet_manyRecords (r : ℕ) : MeasurableSet (manyRecords r) := by
  induction r with
  | zero => rw [show manyRecords 0 = Set.univ by ext ω; simp [manyRecords]]; exact .univ
  | succ r ih =>
    rw [manyRecords_succ]
    exact MeasurableSet.iUnion fun j => (measurableSet_firstWeak j).inter
      (ih.preimage (measurable_shiftWalk _))

private lemma firstWeak_inter_shift (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (j : ℕ) (E : Set (ℕ → ℤ)) (hE : MeasurableSet E) :
    let P := Measure.infinitePi fun _ : ℕ => ν
    P (firstWeak j ∩ shiftWalk (j + 1) ⁻¹' E) = P (firstWeak j) * P E := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let S := Set.Iio (j + 1)
  let T := Set.Ici (j + 1)
  let left (ω : ℕ → ℤ) (i : S) := ω i
  let right (ω : ℕ → ℤ) (i : T) := ω i
  let extend (x : S → ℤ) (i : ℕ) := if h : i < j + 1 then x ⟨i, h⟩ else 0
  let shift (x : T → ℤ) (i : ℕ) := x ⟨j + 1 + i, by simp [T]⟩
  have hcoords : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
  have hind : IndepFun left right P :=
    hcoords.indepFun_set S T (Set.Iio_disjoint_Ici le_rfl) (by fun_prop)
  have hmextend : Measurable extend := by
    apply Measurable.of_eval
    intro i
    by_cases h : i < j + 1
    · simpa only [extend, dite_eq_left h] using
        (measurable_pi_apply (⟨i, h⟩ : S))
    · simp only [extend, dite_eq_right h]
      exact measurable_const
  have hmshift : Measurable shift :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hset : (extend ∘ left) ⁻¹' firstWeak j = firstWeak j := by
    ext ω
    have hpath (k : ℕ) (hk : k ≤ j + 1) :
        walkPath (extend (left ω)) k = walkPath ω k := by
      unfold walkPath
      apply Finset.sum_congr rfl
      intro i hi
      simp only [left, extend, dite_eq_left ((Finset.mem_range.mp hi).trans_le hk)]
    change (0 ≤ walkPath (extend (left ω)) (j + 1) ∧
      ∀ k < j, walkPath (extend (left ω)) (k + 1) < 0) ↔
      (0 ≤ walkPath ω (j + 1) ∧ ∀ k < j, walkPath ω (k + 1) < 0)
    rw [hpath _ le_rfl]
    exact and_congr_right fun _ => forall_congr' fun k =>
      imp_congr_right fun hk => by rw [hpath _ (by omega)]
  have hsplit := (hind.comp hmextend hmshift).measure_inter_preimage_eq_mul
    (firstWeak j) E (measurableSet_firstWeak j) hE
  change P ((extend ∘ left) ⁻¹' firstWeak j ∩ shiftWalk (j + 1) ⁻¹' E) =
    P ((extend ∘ left) ⁻¹' firstWeak j) * P (shiftWalk (j + 1) ⁻¹' E) at hsplit
  rw [hset] at hsplit
  have hmap : P.map (shiftWalk (j + 1)) = P :=
    Measure.map_infinitePi_infinitePi_of_inj (add_right_injective (j + 1))
  rw [← Measure.map_apply (measurable_shiftWalk _) hE, hmap] at hsplit
  exact hsplit

private lemma manyRecords_mass (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (p : ℝ) (hp : Tendsto (weakLadderTail ν) atTop (𝓝 p)) (r : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).real (manyRecords r) = (1 - p) ^ r := by
  classical
  let P := Measure.infinitePi fun _ : ℕ => ν
  let E (n : ℕ) : Set (ℕ → ℤ) := {ω | ∀ k < n, walkPath ω (k + 1) < 0}
  have hdiff : Pairwise fun i j => Disjoint (firstWeak i) (firstWeak j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hj.2 i h).not_ge hi.1
    · exact (hi.2 j h).not_ge hj.1
  have heq : (⋃ j, firstWeak j) = (⋂ n, E n)ᶜ := by
    ext ω
    constructor
    · intro h hneg
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact ((Set.mem_iInter.mp hneg (j + 1)) j (Nat.lt_succ_self j)).not_ge hj.1
    · intro hn
      have hex : ∃ k, 0 ≤ walkPath ω (k + 1) := by
        by_contra he
        apply hn
        exact Set.mem_iInter.mpr fun n k hk =>
          lt_of_not_ge fun hn => he ⟨k, hn⟩
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex,
        fun k hk => lt_of_not_ge (Nat.find_min hex hk)⟩
  have hlim := tendsto_measure_iInter_atTop (μ := P) (s := E)
    (fun n => (measurableSet_weakLadderTail n).nullMeasurableSet)
    (fun _ _ hle _ h k hk => h k (hk.trans_le hle)) ⟨0, measure_ne_top _ _⟩
  have hnone : P.real (⋂ n, E n) = p :=
    tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim) hp
  have hsome : P.real (⋃ j, firstWeak j) = 1 - p := by
    rw [heq, probReal_compl_eq_one_sub (MeasurableSet.iInter measurableSet_weakLadderTail), hnone]
  induction r with
  | zero =>
    rw [show manyRecords 0 = Set.univ by ext ω; simp [manyRecords], probReal_univ, pow_zero]
  | succ r ih =>
    have hr : P (manyRecords (r + 1)) = P (⋃ j, firstWeak j) * P (manyRecords r) := by
      rw [manyRecords_succ, measure_iUnion (fun i j hij => (hdiff hij).mono
        Set.inter_subset_left Set.inter_subset_left)
        (fun j => (measurableSet_firstWeak j).inter
          ((measurableSet_manyRecords r).preimage (measurable_shiftWalk _))),
        measure_iUnion hdiff measurableSet_firstWeak, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun j => firstWeak_inter_shift ν j _ (measurableSet_manyRecords r)
    rw [measureReal_def, hr, ENNReal.toReal_mul,
      show (P (⋃ j, firstWeak j)).toReal = 1 - p from hsome,
      show (P (manyRecords r)).toReal = (1 - p) ^ r from ih, pow_succ, mul_comm]

private lemma measurable_recordCount (n : ℕ) : Measurable fun ω => recordCount ω n := by
  classical
  let E (k : ℕ) : Set (ℕ → ℤ) := {ω | weakRecord ω (k + 1)}
  have hE (k : ℕ) : MeasurableSet (E k) := by
    have he : E k = ⋂ (i : ℕ) (_ : i ≤ k + 1), {ω | walkPath ω i ≤ walkPath ω (k + 1)} := by
      ext ω
      simp [E, weakRecord]
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (measurable_walkPath _) (measurable_walkPath _)
  have he (ω : ℕ → ℤ) : recordCount ω n = ∑ i ∈ Finset.range n,
      (E i).indicator (fun _ => (1 : ℕ)) ω := by
    simp only [recordCount, Finset.card_filter, Set.indicator_apply, E, Set.mem_ofPred_eq]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (hE i)

/-- The all-time count agrees with the finite count as soon as the record times stop, and returns
zero when there are infinitely many records. -/
def fullRecordCount (ω : ℕ → ℤ) : ℕ := liminf (recordCount ω) atTop

lemma measurable_fullRecordCount : Measurable fullRecordCount :=
  Measurable.liminf measurable_recordCount

lemma fullRecordCount_eq_of_not_late (ω : ℕ → ℤ) (K : ℕ) (hK : ω ∉ lateWalk (K + 1)) :
    fullRecordCount ω = recordCount ω K := by
  have he : recordCount ω =ᶠ[atTop] fun _ => recordCount ω K := by
    filter_upwards [eventually_ge_atTop K] with n hn
    classical
    unfold recordCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, hrec⟩
      by_cases h : i < K
      · exact ⟨h, hrec⟩
      · have hnneg := hrec 0 (Nat.zero_le _)
        simp only [walkPath, Finset.range_zero, Finset.sum_empty] at hnneg
        exact (hK ⟨i + 1, by omega, hnneg⟩).elim
    · exact fun ⟨hi, hrec⟩ => ⟨hi.trans_le hn, hrec⟩
  rw [fullRecordCount, liminf_congr he, liminf_const]

lemma fullRecordCount_law (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp₀ : p ≠ 0) (hp : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ))) :
    (Measure.infinitePi fun _ : ℕ => ν).map fullRecordCount = geometricMeasure p := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hc : P (⋂ K : ℕ, lateWalk K) = 0 := by
    have hl := tendsto_measure_iInter_atTop (μ := P) (s := lateWalk)
      (fun K => (measurableSet_lateWalk K).nullMeasurableSet)
      (fun _ _ hle _ ⟨j, hj, hw⟩ => ⟨j, hle.trans hj, hw⟩) ⟨0, measure_ne_top _ _⟩
    have heq := tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl)
      (lateWalk_tendsto ν hi hm)
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne' heq
  have ha (r : ℕ) : fullRecordCount ⁻¹' Set.Ici r =ᵐ[P] manyRecords r := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hc] with ω hω
    obtain ⟨K, hK⟩ : ∃ K, ω ∉ lateWalk K := by
      simpa only [Set.mem_iInter, not_forall] using hω
    have hnot (n : ℕ) (hn : K ≤ n) : ω ∉ lateWalk (n + 1) := by
      rintro ⟨j, hj, hw⟩
      exact hK ⟨j, by omega, hw⟩
    have he := fullRecordCount_eq_of_not_late ω K (hnot K le_rfl)
    apply propext
    change r ≤ fullRecordCount ω ↔ ∃ n, r ≤ recordCount ω n
    constructor
    · exact fun h => ⟨K, by simpa only [he] using h⟩
    · rintro ⟨n, hn⟩
      have hEq := fullRecordCount_eq_of_not_late ω (max n K) (hnot _ (le_max_right _ _))
      exact hEq ▸ hn.trans (recordCount_mono ω (le_max_left n K))
  have htail (r : ℕ) : (P.map fullRecordCount).real (Set.Ici r) = (1 - (p : ℝ)) ^ r := by
    rw [map_measureReal_apply measurable_fullRecordCount MeasurableSet.of_discrete,
      measureReal_def, measure_congr (ha r)]
    exact manyRecords_mass ν p hp r
  apply Measure.ext_of_singleton
  intro r
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (P.map fullRecordCount).real {r} = (geometricMeasure p).real {r}
  have hs : ({r} : Set ℕ) = Set.Ici r \ Set.Ici (r + 1) := by
    ext n
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  rw [hs, measureReal_sdiff (by intro n hn; exact (Nat.le_succ r).trans hn)
    MeasurableSet.of_discrete, htail, htail, ← hs, geometricMeasure_real_singleton hp₀, pow_succ]
  ring

end

end BGW.LocallyFinite.NongenericHeight
