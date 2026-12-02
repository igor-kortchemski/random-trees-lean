/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Skorokhod.AldousCriterionModulus
import all BGW.Skorokhod.AldousCriterionOptional

/-!
# Metric-valued successive exits for Aldous's criterion
-/

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace BGW.Skorokhod.MetricAldousModulusAux



variable {T : ℝ} {E : Type*} [MetricSpace E]

private theorem uniform_of_sequence {A : Type*} (a₀ : A)
    (q : ℕ → A → ℝ → ℝ≥0∞)
    (hq : ∀ a : ℕ → A, ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n => q n (a n) (h n)) atTop (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ a, ∀ h : ℝ,
      0 ≤ h → h ≤ δ → q n a h ≤ η := by
  classical
  by_contra hnot
  push Not at hnot
  let d (k : ℕ) : ℝ := 1 / (k + 1)
  have hd (k : ℕ) : 0 < d k := by dsimp [d]; positivity
  have hbad : ∀ k, ∃ᶠ n in atTop, ∃ a h,
      0 ≤ h ∧ h ≤ d k ∧ η < q n a h := by
    intro k
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n, hn, a, h, hh, hhd, hq⟩ := hnot (d k) (hd k) N
    exact ⟨n, hn, a, h, hh, hhd, hq⟩
  obtain ⟨v, hv, hbad⟩ := extraction_forall_of_frequently hbad
  choose a h hh hhd hlarge using hbad
  let a' := Function.extend v a (fun _ => a₀)
  let h' := Function.extend v h (fun _ => (0 : ℝ))
  have ha' (k) : a' (v k) = a k := hv.injective.extend_apply _ _ k
  have hh' (k) : h' (v k) = h k := hv.injective.extend_apply _ _ k
  have hzero (n) (hn : ¬ ∃ k, v k = n) : h' n = 0 :=
    Function.extend_apply' _ _ n hn
  have hnonneg (n) : 0 ≤ h' n := by
    by_cases hn : ∃ k, v k = n
    · obtain ⟨k, rfl⟩ := hn
      rw [hh']
      exact hh k
    · rw [hzero n hn]
  have hlim : Tendsto h' atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans_le (hnonneg n)
    · intro b hb
      have hdlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hdlim.eventually (gt_mem_nhds hb))
      filter_upwards [eventually_ge_atTop (v K)] with n hn
      by_cases hnv : ∃ k, v k = n
      · obtain ⟨k, rfl⟩ := hnv
        rw [hh']
        exact (hhd k).trans_lt (hK k (hv.le_iff_le.mp hn))
      · rw [hzero n hnv]
        exact hb
  have hsmall := ((hq a' h' hnonneg hlim).comp hv.tendsto_atTop).eventually
    (gt_mem_nhds hη)
  obtain ⟨k, hk⟩ := hsmall.exists
  change q (v k) (a' (v k)) (h' (v k)) < η at hk
  rw [ha', hh'] at hk
  exact (not_lt_of_gt (hlarge k)) hk

/-- The sequence form of Aldous's condition gives an eventual bound uniform over
bounded stopping times and sufficiently small nonnegative deterministic increments.

Reference: Billingsley 1999, Section 16. -/
private theorem exists_uniform_aldous_bound (hT : 0 < T)
    {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n))
    (𝓕 : ∀ n, Filtration (Set.Icc (0 : ℝ) T) (m n))
    (X : ∀ n, Ω n → D T E)
    (hAldous : ∀ (τ : ∀ n, Ω n → Set.Icc (0 : ℝ) T),
      (∀ n, IsStopTime (𝓕 n) (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => P n {ω | ε ≤ dist
          (X n ω (Set.projIcc 0 T hT.le (τ n ω + h n))) (X n ω (τ n ω))})
        atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ τ : Ω n → Set.Icc (0 : ℝ) T,
      IsStopTime (𝓕 n) τ → ∀ h : ℝ, 0 ≤ h → h ≤ δ →
        P n {ω | ε ≤ dist (X n ω (Set.projIcc 0 T hT.le (τ ω + h))) (X n ω (τ ω))} ≤
          ENNReal.ofReal η := by
  classical
  let A := {τ : ∀ n, Ω n → Set.Icc (0 : ℝ) T // ∀ n, IsStopTime (𝓕 n) (τ n)}
  let a₀ : A := ⟨fun _ _ => ⟨0, le_rfl, hT.le⟩, fun n => isStopTime_const (𝓕 n) _⟩
  let q (n : ℕ) (a : A) (h : ℝ) : ℝ≥0∞ :=
    P n {ω | ε ≤ dist (X n ω (Set.projIcc 0 T hT.le (a.1 n ω + h))) (X n ω (a.1 n ω))}
  have hq : ∀ a : ℕ → A, ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) →
      Tendsto h atTop (𝓝 0) → Tendsto (fun n => q n (a n) (h n)) atTop (𝓝 0) := by
    intro a h hh hlim
    exact hAldous (fun n => (a n).1 n) (fun n => (a n).2 n) h hh hlim ε hε
  obtain ⟨δ, hδ, N, hbound⟩ := uniform_of_sequence a₀ q hq (ENNReal.ofReal_pos.mpr hη)
  refine ⟨δ, hδ, N, fun n hn τ hτ h hh hhd => ?_⟩
  let a : A := ⟨Function.update a₀.1 n τ, by
    intro k
    by_cases hk : k = n
    · subst k
      simpa using hτ
    · simpa [Function.update_of_ne hk] using a₀.2 k⟩
  simpa [q, a] using hbound n hn a h hh hhd



variable {T : ℝ} {E : Type*} [MetricSpace E] {Ω : Type*} {m : MeasurableSpace Ω}

/-- Evaluation along rounded times converges by right continuity, including at the horizon.

Reference: Billingsley 1999, Section 16. -/
private theorem tendsto_eval_aldousRoundTime (hT : 0 ≤ T) (f : D T E) (t : Icc (0 : ℝ) T) :
    Tendsto (fun j => f (aldousRoundTime hT j t)) atTop (𝓝 (f t)) := by
  by_cases ht : (t : ℝ) = T
  · have heq (j) : aldousRoundTime hT j t = t :=
      le_antisymm (by exact (aldousRoundTime hT j t).2.2.trans_eq ht.symm)
        (le_aldousRoundTime hT j t)
    simp only [heq]
    exact tendsto_const_nhds
  · apply ((isCadlag f).isRightContinuous t).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_aldousRoundTime hT t,
      Eventually.of_forall fun j => lt_aldousRoundTime hT j (lt_of_le_of_ne t.2.2 ht)⟩



variable {T : ℝ} {E : Type*} [MetricSpace E] [MeasurableSpace E]
  [BorelSpace E] [TopologicalSpace.SeparableSpace E] {Ω : Type*} {m : MeasurableSpace Ω}

/-- A path stopped at `t` is measurable for `𝓕 t` when its coordinates are adapted.

Reference: Billingsley 1999, Section 16. -/
private theorem measurable_stop_of_adapted (𝓕 : Filtration (Icc (0 : ℝ) T) m)
    (X : Ω → D T E) (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t))
    (t : Icc (0 : ℝ) T) : Measurable[𝓕 t] (fun ω => stop (t : ℝ) (X ω)) := by
  have hEval (s : Icc (0 : ℝ) T) :
      Measurable[𝓕 t] (fun ω => (stop (t : ℝ) (X ω)) s) := by
    let u : Icc (0 : ℝ) T := ⟨max 0 (min (s : ℝ) t), le_max_left _ _,
      max_le (t.2.1.trans t.2.2) ((min_le_right _ _).trans t.2.2)⟩
    have hut : u ≤ t := max_le t.2.1 (min_le_right _ _)
    exact (hadapted u).mono (𝓕.mono hut) le_rfl
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun ω => stop (t : ℝ) (X ω))
      (inferInstance : MeasurableSpace (D T E)) ≤ 𝓕 t
  rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := E) (S := univ)
    dense_univ (t.2.1.trans t.2.2) (mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro s _
  exact (hEval s).comap_le

/-- An optional time capped at `t` is measurable for `𝓕 t`.

Reference: Billingsley 1999, Section 16. -/
private theorem IsOptionalTime.measurable_min {𝓕 : Filtration (Icc (0 : ℝ) T) m}
    {σ : Ω → Icc (0 : ℝ) T} (hσ : IsOptionalTime 𝓕 σ) (t : Icc (0 : ℝ) T) :
    Measurable[𝓕 t] (fun ω => min (σ ω) t) := by
  apply measurable_of_Iio
  intro s
  by_cases hts : t < s
  · have hall : ∀ ω, min (σ ω) t < s := fun ω => (min_le_right _ _).trans_lt hts
    simp only [preimage, mem_Iio, hall, ofPred_true, MeasurableSet.univ]
  · have hst : s ≤ t := le_of_not_gt hts
    simpa only [preimage, mem_Iio, min_lt_iff, hts, or_false] using
      𝓕.mono hst _ (hσ s)

/-- Evaluation at an optional time capped at `t` is measurable for `𝓕 t`.

Reference: Billingsley 1999, Section 16. -/
private theorem IsOptionalTime.measurable_eval_min {𝓕 : Filtration (Icc (0 : ℝ) T) m}
    {σ : Ω → Icc (0 : ℝ) T} (hσ : IsOptionalTime 𝓕 σ)
    (X : Ω → D T E) (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t))
    (t : Icc (0 : ℝ) T) : Measurable[𝓕 t] (fun ω => X ω (min (σ ω) t)) := by
  have hmeas := measurable_eval₂.comp
    ((measurable_stop_of_adapted 𝓕 X hadapted t).prodMk
      (MetricAldousModulusAux.IsOptionalTime.measurable_min hσ t))
  convert hmeas using 1
  funext ω
  change X ω (min (σ ω) t) = (stop (t : ℝ) (X ω)) (min (σ ω) t)
  apply congrArg (X ω)
  apply Subtype.ext
  change ((min (σ ω) t : Icc (0 : ℝ) T) : ℝ) =
    max 0 (min ((min (σ ω) t : Icc (0 : ℝ) T) : ℝ) (t : ℝ))
  have hmin : (((min (σ ω) t : Icc (0 : ℝ) T) : ℝ)) ≤ (t : ℝ) := min_le_right (σ ω) t
  rw [min_eq_left hmin, max_eq_right (min (σ ω) t).2.1]

/-- A strict displacement at a deterministic time after an optional time is an adapted event.

Reference: Billingsley 1999, Section 16. -/
private theorem IsOptionalTime.measurableSet_displacement {𝓕 : Filtration (Icc (0 : ℝ) T) m}
    {σ : Ω → Icc (0 : ℝ) T} (hσ : IsOptionalTime 𝓕 σ)
    (X : Ω → D T E) (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t))
    (t : Icc (0 : ℝ) T) (ε : ℝ) :
    MeasurableSet[𝓕 t] {ω | σ ω < t ∧ ε < dist (X ω t) (X ω (σ ω))} := by
  have heq : {ω | σ ω < t ∧ ε < dist (X ω t) (X ω (σ ω))} =
      {ω | σ ω < t} ∩ {ω | ε < dist (X ω t) (X ω (min (σ ω) t))} := by
    ext ω
    by_cases hω : σ ω < t
    · simp only [mem_ofPred_eq, mem_inter_iff, hω, true_and, min_eq_left hω.le]
    · simp only [mem_ofPred_eq, mem_inter_iff, hω, false_and]
  rw [heq]
  refine (hσ t).inter ?_
  have hdist : Measurable[𝓕 t] (fun ω =>
      dist (X ω t) (X ω (min (σ ω) t))) :=
    @Measurable.dist E Ω _ _ _ (𝓕 t) _ _ _
      (hadapted t) (MetricAldousModulusAux.IsOptionalTime.measurable_eval_min hσ X hadapted t)
  exact measurableSet_lt measurable_const hdist



variable {T : ℝ} {E : Type*} [MetricSpace E]

/-- Times of strict exits from the ball about `f s`, together with the terminal sentinel.

Reference: Billingsley 1999, Section 16. -/
private def aldousExitSet (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T) : Set ℝ :=
  insert T (Subtype.val '' {u : Icc (0 : ℝ) T | s < u ∧ ε < dist (f u) (f s)})

/-- The terminal sentinel makes the exit set nonempty.

Reference: Billingsley 1999, Section 16. -/
private theorem aldousExitSet_nonempty (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T) :
    (aldousExitSet f ε s).Nonempty := ⟨T, Or.inl rfl⟩

/-- Every candidate exit is at or after the starting time.

Reference: Billingsley 1999, Section 16. -/
private theorem aldousExitSet_lower (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T) :
    ∀ u ∈ aldousExitSet f ε s, (s : ℝ) ≤ u := by
  intro u hu
  rcases hu with rfl | ⟨v, hv, rfl⟩
  · exact s.2.2
  · exact hv.1.le

/-- First strict exit from the ball of radius `ε` about `f s` after `s`, capped at `T`.

Reference: Billingsley 1999, Section 16. -/
private noncomputable def aldousExitTime (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T) :
    Icc (0 : ℝ) T := by
  refine ⟨sInf (aldousExitSet f ε s), ?_, ?_⟩
  · exact s.2.1.trans
      (le_csInf (aldousExitSet_nonempty f ε s) (aldousExitSet_lower f ε s))
  · exact csInf_le ⟨(s : ℝ), aldousExitSet_lower f ε s⟩ (Or.inl rfl)

/-- The capped next exit is no earlier than the starting time.

Reference: Billingsley 1999, Section 16. -/
private theorem le_aldousExitTime (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T) :
    s ≤ aldousExitTime f ε s := by
  exact le_csInf (aldousExitSet_nonempty f ε s) (aldousExitSet_lower f ε s)

/-- Before the next strict exit, the path stays within the prescribed radius.

Reference: Billingsley 1999, Section 16. -/
private theorem dist_le_before_aldousExitTime (f : D T E) {ε : ℝ}
    {s u : Icc (0 : ℝ) T} (hε : 0 ≤ ε) (hsu : s ≤ u)
    (hu : u < aldousExitTime f ε s) : dist (f u) (f s) ≤ ε := by
  by_contra! hbad
  have hsu' : s < u := lt_of_le_of_ne hsu (by
    intro heq
    subst u
    have : ε < 0 := by simpa only [dist_self] using hbad
    exact (not_lt_of_ge hε) this)
  have hmem : (u : ℝ) ∈ aldousExitSet f ε s := Or.inr ⟨u, ⟨hsu', hbad⟩, rfl⟩
  have hle := csInf_le ⟨(s : ℝ), aldousExitSet_lower f ε s⟩ hmem
  exact (not_le_of_gt hu) hle

/-- Positive-radius exits strictly advance before the horizon, by right continuity.

Reference: Billingsley 1999, Section 16. -/
private theorem lt_aldousExitTime (f : D T E) {ε : ℝ} (hε : 0 < ε)
    {s : Icc (0 : ℝ) T} (hs : (s : ℝ) < T) : s < aldousExitTime f ε s := by
  obtain ⟨d, hd, hclose⟩ := exists_right_oscillation f s hε
  let b := min ((s : ℝ) + d) T
  have hsb : (s : ℝ) < b := lt_min (lt_add_of_pos_right _ hd) hs
  have hb : b ≤ (aldousExitTime f ε s : ℝ) := by
    apply le_csInf (aldousExitSet_nonempty f ε s)
    intro u hu
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · exact min_le_right _ _
    · by_contra! hlt
      have hnear : (v : ℝ) < (s : ℝ) + d := hlt.trans_le (min_le_left _ _)
      have hsmall := hclose v hv.1.le hnear
      
      exact (not_lt_of_gt hv.2) hsmall
  exact hsb.trans_le hb

/-- Successive strict exits from balls of radius `ε`, with the terminal time absorbing.

Reference: Billingsley 1999, Section 16. -/
private noncomputable def aldousExitTimes (hT : 0 ≤ T) (f : D T E) (ε : ℝ) :
    ℕ → Icc (0 : ℝ) T
  | 0 => ⟨0, le_rfl, hT⟩
  | k + 1 => aldousExitTime f ε (aldousExitTimes hT f ε k)

/-- At a nonterminal strict exit, the displacement is at least the exit radius.

Reference: Billingsley 1999, Section 16. -/
private theorem le_dist_aldousExitTime (f : D T E) (ε : ℝ) (s : Icc (0 : ℝ) T)
    (hterminal : (aldousExitTime f ε s : ℝ) < T) :
    ε ≤ dist (f (aldousExitTime f ε s)) (f s) := by
  by_contra! hsmall
  let a := aldousExitTime f ε s
  obtain ⟨d, hd, hclose⟩ := exists_right_oscillation f a (sub_pos.mpr hsmall)
  let b := min ((a : ℝ) + d) T
  have hab : (a : ℝ) < b := lt_min (lt_add_of_pos_right _ hd) hterminal
  have hba : b ≤ (a : ℝ) := by
    apply le_csInf (aldousExitSet_nonempty f ε s)
    intro u hu
    rcases hu with rfl | ⟨v, hv, rfl⟩
    · exact min_le_right _ _
    · by_contra! hlt
      have hav : a ≤ v := csInf_le ⟨(s : ℝ), aldousExitSet_lower f ε s⟩
        (Or.inr ⟨v, hv, rfl⟩)
      have hnear : (v : ℝ) < (a : ℝ) + d := hlt.trans_le (min_le_left _ _)
      have hdist := hclose v hav hnear
      
      have htri := dist_triangle (f v) (f a) (f s)
      change dist (f a) (f s) < ε at hsmall
      linarith [hv.2]
  exact (not_le_of_gt hab) hba

/-- If a strict displacement occurs, the capped exit also has a large displacement,
including when the exit is at the horizon.

Reference: Billingsley 1999, Section 16. -/
private theorem le_dist_aldousExitTime_of_exists (f : D T E) {ε : ℝ} (hε : 0 ≤ ε)
    (s : Icc (0 : ℝ) T) (hex : ∃ u : Icc (0 : ℝ) T, s ≤ u ∧ ε < dist (f u) (f s)) :
    ε ≤ dist (f (aldousExitTime f ε s)) (f s) := by
  by_cases ht : (aldousExitTime f ε s : ℝ) < T
  · exact le_dist_aldousExitTime f ε s ht
  · have htop : (aldousExitTime f ε s : ℝ) = T :=
      le_antisymm (aldousExitTime f ε s).2.2 (le_of_not_gt ht)
    obtain ⟨u, hsu, hbig⟩ := hex
    have hu : u ≤ aldousExitTime f ε s := by
      change (u : ℝ) ≤ (aldousExitTime f ε s : ℝ)
      exact u.2.2.trans_eq htop.symm
    by_cases hlt : u < aldousExitTime f ε s
    · exact False.elim ((not_lt_of_ge
        (dist_le_before_aldousExitTime f hε hsu hlt)) hbig)
    · have heq : u = aldousExitTime f ε s := le_antisymm hu (le_of_not_gt hlt)
      simpa only [heq] using hbig.le

/-- Successive capped exits form a nondecreasing sequence.

Reference: Billingsley 1999, Section 16. -/
private theorem monotone_aldousExitTimes (hT : 0 ≤ T) (f : D T E) (ε : ℝ) :
    Monotone (aldousExitTimes hT f ε) := by
  apply monotone_nat_of_le_succ
  intro k
  exact le_aldousExitTime f ε _

private theorem aldousExitTime_lt_iff (f : D T E) (ε : ℝ) (s t : Icc (0 : ℝ) T) :
    aldousExitTime f ε s < t ↔ ∃ u : Icc (0 : ℝ) T,
      s < u ∧ ε < dist (f u) (f s) ∧ u < t := by
  constructor
  · intro h
    obtain ⟨v, hv, hvt⟩ := (csInf_lt_iff ⟨(s : ℝ), aldousExitSet_lower f ε s⟩
      (aldousExitSet_nonempty f ε s)).mp h
    rcases hv with rfl | ⟨u, hu, rfl⟩
    · exact False.elim ((not_lt_of_ge t.2.2) hvt)
    · exact ⟨u, hu.1, hu.2, hvt⟩
  · rintro ⟨u, hsu, hbig, hut⟩
    have hle := csInf_le ⟨(s : ℝ), aldousExitSet_lower f ε s⟩
      (show (u : ℝ) ∈ aldousExitSet f ε s from Or.inr ⟨u, ⟨hsu, hbig⟩, rfl⟩)
    exact hle.trans_lt hut

/-- Rational evaluations detect strict exits before a fixed time.

Reference: Billingsley 1999, Section 16. -/
private theorem aldousExitTime_lt_iff_rat (f : D T E) (ε : ℝ) (s t : Icc (0 : ℝ) T) :
    aldousExitTime f ε s < t ↔
      ∃ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T ∧ (q : ℝ) < t},
        s < ⟨(q.val : ℝ), q.2.1⟩ ∧ ε < dist (f ⟨(q.val : ℝ), q.2.1⟩) (f s) := by
  rw [aldousExitTime_lt_iff]
  constructor
  · rintro ⟨u, hsu, hbig, hut⟩
    obtain ⟨d, hd, hclose⟩ := exists_right_oscillation f u (sub_pos.mpr hbig)
    obtain ⟨q, huq, hq⟩ := exists_rat_btwn
      (show (u : ℝ) < min (t : ℝ) ((u : ℝ) + d) from
        lt_min hut (lt_add_of_pos_right _ hd))
    have hqt : (q : ℝ) < t := hq.trans_le (min_le_left _ _)
    have hqd : (q : ℝ) < (u : ℝ) + d := hq.trans_le (min_le_right _ _)
    have hqI : (q : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨u.2.1.trans huq.le, hqt.le.trans t.2.2⟩
    let v : Icc (0 : ℝ) T := ⟨q, hqI⟩
    have huv : u < v := huq
    refine ⟨⟨q, hqI, hqt⟩, hsu.trans huv, ?_⟩
    have hsmall := hclose v huv.le hqd
    rw [dist_comm (f v)] at hsmall
    have htri := dist_triangle (f u) (f v) (f s)
    change ε < dist (f v) (f s)
    linarith
  · rintro ⟨q, hsq, hbig⟩
    exact ⟨⟨q.val, q.2.1⟩, hsq, hbig, q.2.2⟩

/-- The next strict exit after an optional time is optional for every adapted càdlàg process.

Reference: Billingsley 1999, Section 16. -/
private theorem IsOptionalTime.aldousExitTime {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration (Icc (0 : ℝ) T) m} {σ : Ω → Icc (0 : ℝ) T}
    (hσ : IsOptionalTime 𝓕 σ) (X : Ω → D T E)
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t)) (ε : ℝ) :
    IsOptionalTime 𝓕 (fun ω => MetricAldousModulusAux.aldousExitTime (X ω) ε (σ ω)) := by
  intro t
  have heq : {ω | MetricAldousModulusAux.aldousExitTime (X ω) ε (σ ω) < t} =
      ⋃ q : {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T ∧ (q : ℝ) < t},
        {ω | σ ω < ⟨(q.val : ℝ), q.2.1⟩ ∧
          ε < dist (X ω ⟨(q.val : ℝ), q.2.1⟩) (X ω (σ ω))} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, aldousExitTime_lt_iff_rat]
  rw [heq]
  apply MeasurableSet.iUnion
  intro q
  exact 𝓕.mono q.2.2.le _
    (MetricAldousModulusAux.IsOptionalTime.measurableSet_displacement
      hσ X hadapted ⟨q.val, q.2.1⟩ ε)

/-- Every finite stage of the successive-exit construction is an optional time.

Reference: Billingsley 1999, Section 16. -/
private theorem isOptionalTime_aldousExitTimes {Ω : Type*} {m : MeasurableSpace Ω}
    (hT : 0 ≤ T) (𝓕 : Filtration (Icc (0 : ℝ) T) m) (X : Ω → D T E)
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    (hadapted : ∀ t, Measurable[𝓕 t] (fun ω => X ω t)) (ε : ℝ) (k : ℕ) :
    IsOptionalTime 𝓕 (fun ω => aldousExitTimes hT (X ω) ε k) := by
  induction k with
  | zero =>
    intro t
    change MeasurableSet[𝓕 t] {ω : Ω | (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T) < t}
    exact MeasurableSet.const _
  | succ k ih => exact MetricAldousModulusAux.IsOptionalTime.aldousExitTime ih X hadapted ε



variable {T : ℝ} {E : Type*} [MetricSpace E]

/-- Evaluation at a capped fixed offset after rounded times converges from the right.

Reference: Billingsley 1999, Section 16. -/
private theorem tendsto_eval_aldousRoundTime_add (hT : 0 ≤ T) (f : D T E)
    (t : Icc (0 : ℝ) T) (h : ℝ) :
    Tendsto (fun j => f (projIcc 0 T hT ((aldousRoundTime hT j t : ℝ) + h)))
      atTop (𝓝 (f (projIcc 0 T hT ((t : ℝ) + h)))) := by
  let u := projIcc 0 T hT ((t : ℝ) + h)
  have hc : ContinuousWithinAt f (Ici u) u := by
    have heq : Ici u = insert u (Ioi u) := by
      ext v
      simp only [mem_Ici, mem_insert_iff, mem_Ioi, le_iff_lt_or_eq]
      simp only [eq_comm, or_comm]
    rw [heq]
    exact ((isCadlag f).isRightContinuous u).insert
  apply hc.tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact continuous_projIcc.continuousAt.tendsto.comp
      (((continuous_subtype_val.tendsto t).comp (tendsto_aldousRoundTime hT t)).add_const h)
  · apply Eventually.of_forall
    intro j
    apply monotone_projIcc hT
    have hle : (t : ℝ) ≤ (aldousRoundTime hT j t : ℝ) := le_aldousRoundTime hT j t
    linarith

/-- Uniform bounds for closed threshold events pass to a strict threshold event at a
pointwise limit, even when the events are measured by outer measure.

Reference: Billingsley 1999, Section 16. -/
private theorem measure_lt_le_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {ε : ℝ} {η : ℝ≥0∞}
    (hlim : ∀ ω, Tendsto (fun j => Y j ω) atTop (𝓝 (Z ω)))
    (hbound : ∀ j, P {ω | ε ≤ Y j ω} ≤ η) : P {ω | ε < Z ω} ≤ η := by
  let A (N : ℕ) : Set Ω := ⋂ j ≥ N, {ω | ε ≤ Y j ω}
  have hmono : Monotone A := by
    intro N M hNM ω hω
    simp only [A, mem_iInter, mem_ofPred_eq] at hω ⊢
    exact fun j hj => hω j (hNM.trans hj)
  have hsub : {ω | ε < Z ω} ⊆ ⋃ N, A N := by
    intro ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hlim ω).eventually (lt_mem_nhds hω))
    exact mem_iUnion.mpr ⟨N, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => (hN j hj).le⟩
  apply (measure_mono hsub).trans
  rw [hmono.measure_iUnion]
  apply iSup_le
  intro N
  apply le_trans (measure_mono ?_) (hbound N)
  intro ω hω
  exact mem_iInter.mp (mem_iInter.mp hω N) le_rfl

/-- Aldous's sequence condition gives a uniform strict-increment bound at optional times.

Reference: Billingsley 1999, Section 16. -/
private theorem exists_uniform_aldous_optional_bound (hT : 0 < T)
    {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n))
    (𝓕 : ∀ n, Filtration (Icc (0 : ℝ) T) (m n))
    (X : ∀ n, Ω n → D T E)
    (hAldous : ∀ (τ : ∀ n, Ω n → Icc (0 : ℝ) T), (∀ n, IsStopTime (𝓕 n) (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => P n {ω | ε ≤ dist
          (X n ω (projIcc 0 T hT.le (τ n ω + h n))) (X n ω (τ n ω))})
        atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ σ : Ω n → Icc (0 : ℝ) T,
      IsOptionalTime (𝓕 n) σ → ∀ h : ℝ, 0 ≤ h → h ≤ δ →
        P n {ω | ε < dist (X n ω (projIcc 0 T hT.le (σ ω + h))) (X n ω (σ ω))} ≤
          ENNReal.ofReal η := by
  obtain ⟨δ, hδ, N, hbound⟩ := exists_uniform_aldous_bound hT P 𝓕 X hAldous hε hη
  refine ⟨δ, hδ, N, fun n hn σ hσ h hh hhd => ?_⟩
  apply measure_lt_le_of_tendsto (P n)
    (Y := fun j ω => dist (X n ω (projIcc 0 T hT.le
      ((aldousRoundTime hT.le j (σ ω) : ℝ) + h)))
        (X n ω (aldousRoundTime hT.le j (σ ω))))
  · intro ω
    simpa only [dist_self] using
      ((tendsto_eval_aldousRoundTime_add hT.le (X n ω) (σ ω) h).dist
        (tendsto_eval_aldousRoundTime hT.le (X n ω) (σ ω)))
  · intro j
    exact hbound n hn _ (hσ.isStopTime_aldousRoundTime hT.le j) h hh hhd

end BGW.Skorokhod.MetricAldousModulusAux
