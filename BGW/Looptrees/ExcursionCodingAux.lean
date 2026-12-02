/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionAncestry
public import BGW.Looptrees.CircleMetric
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Auxiliary estimates for excursion coding

Infimum estimates on ancestral intervals, telescoping bounds for finite chains, and
continuity of the running infimum of an excursion.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical
open BGW.Skorokhod

namespace BGW.Looptrees

/-- The image of a nonempty excursion interval is nonempty. -/
theorem excursionImage_nonempty_aux (f : D 1 ℝ) {s t : unitInterval} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty := by
  exact ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

/-- Excursion images are bounded below by zero. -/
theorem excursionImage_bddBelow_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (s t : unitInterval) : BddBelow (f '' Icc s t) := by
  refine ⟨0, ?_⟩
  rintro y ⟨u, hu, rfl⟩
  exact hf.2.2.1 u

/-- The interval infimum is a lower bound for the path. -/
theorem excursionInf_le_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {s t u : unitInterval} (hu : u ∈ Icc s t) : excursionInf f s t ≤ f u := by
  exact csInf_le (excursionImage_bddBelow_aux f hf s t) ⟨u, hu, rfl⟩

/-- A pointwise lower bound gives a bound for the interval infimum. -/
theorem le_excursionInf_aux (f : D 1 ℝ) {s t : unitInterval} (hst : s ≤ t)
    {c : ℝ} (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ excursionInf f s t := by
  apply le_csInf (excursionImage_nonempty_aux f hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

/-- Enlarging an interval on the left lowers its infimum. -/
theorem excursionInf_mono_left_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s t : unitInterval} (hrs : r ≤ s) (hst : s ≤ t) :
    excursionInf f r t ≤ excursionInf f s t := by
  apply le_excursionInf_aux f hst
  intro u hu
  exact excursionInf_le_aux f hf ⟨hrs.trans hu.1, hu.2⟩

/-- Enlarging an interval on the right lowers its infimum. -/
theorem excursionInf_antitone_right_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s t : unitInterval} (hrs : r ≤ s) (hst : s ≤ t) :
    excursionInf f r t ≤ excursionInf f r s := by
  apply le_excursionInf_aux f hrs
  intro u hu
  exact excursionInf_le_aux f hf ⟨hu.1, hu.2.trans hst⟩

/-- The infimum on a singleton is the path value. -/
theorem excursionInf_self_aux (f : D 1 ℝ) (t : unitInterval) :
    excursionInf f t t = f t := by
  simp [excursionInf]

/-- The left limit at zero is the initial value. -/
theorem leftLim_zero_aux (f : D 1 ℝ) : Function.leftLim f 0 = f 0 := by
  exact leftLim_eq_of_isBot (fun b => b.2.1)

/-- Left limits of excursions are nonnegative. -/
theorem leftLim_nonneg_aux (f : D 1 ℝ) (hf : IsLoopExcursion f) (t : unitInterval) :
    0 ≤ Function.leftLim f t := by
  by_cases ht : t = 0
  · subst t
    rw [leftLim_zero_aux, hf.1]
  · have hpos : 0 < t := bot_lt_iff_ne_bot.mpr ht
    have hnebot : NeBot (𝓝[Iio t] t) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
        (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨0, hpos⟩))]
      exact Set.mem_Iic.mpr le_rfl
    exact ge_of_tendsto (hx := hnebot) ((isCadlag f).tendsto_nhdsLT_leftLim t)
      (Eventually.of_forall fun u => hf.2.2.1 u)

/-- The infimum up to a later time lies below its left limit. -/
theorem excursionInf_le_leftLim_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r s : unitInterval} (hrs : r < s) : excursionInf f r s ≤ Function.leftLim f s := by
  have hnebot : NeBot (𝓝[Iio s] s) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨r, hrs⟩))]
    exact Set.mem_Iic.mpr le_rfl
  let _ := hnebot
  apply ge_of_tendsto ((isCadlag f).tendsto_nhdsLT_leftLim s)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrs)] with u hus hru
  exact excursionInf_le_aux f hf ⟨hru.le, hus.le⟩

/-- Two ancestors give the same earlier infimum over either later horizon. -/
theorem excursionInf_eq_of_ancestor_chain_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {a b t : unitInterval} (_hat : excursionAncestor f a t)
    (hbt : excursionAncestor f b t) (hab : a < b) :
    excursionInf f a t = excursionInf f a b := by
  apply le_antisymm
  · exact excursionInf_antitone_right_aux f hf hab.le hbt.1
  · apply le_excursionInf_aux f (hab.le.trans hbt.1)
    intro u hu
    by_cases hub : u ≤ b
    · exact excursionInf_le_aux f hf ⟨hu.1, hub⟩
    · exact (excursionInf_le_leftLim_aux f hf hab).trans
        (hbt.2.trans (excursionInf_le_aux f hf ⟨le_of_not_ge hub, hu.2⟩))

/-- Total coordinates are the zero extension of raw ancestral coordinates. -/
theorem excursionTotalCoord_eq_if_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (r t : unitInterval) : excursionTotalCoord f r t =
      if excursionAncestor f r t then excursionAncestorCoord f r t else 0 := by
  by_cases hrt : excursionAncestor f r t
  · rw [(excursionTotalCoord_spec f hf r t).2.1 hrt]
    simp [hrt]
  · rw [(excursionTotalCoord_spec f hf r t).2.2.1 hrt]
    simp [hrt]

/-- Telescoping on a finite ancestral chain gives its two endpoint bounds. -/
theorem sum_excursionAncestorCoord_le_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (F : Finset unitInterval) :
    ∀ (t : unitInterval), (∀ r ∈ F, excursionAncestor f r t) →
      (∑ r ∈ F, excursionAncestorCoord f r t) ≤ f t ∧
      ((∀ r ∈ F, r < t) →
        (∑ r ∈ F, excursionAncestorCoord f r t) ≤ Function.leftLim f t) := by
  induction F using Finset.induction_on_max with
  | empty =>
      intro t hF
      simp [hf.2.2.1 t, leftLim_nonneg_aux f hf t]
  | @insert a F hmax ih =>
      intro t hF
      have haF : a ∉ F := by
        intro ha
        exact (lt_irrefl a) (hmax a ha)
      have hat : excursionAncestor f a t := hF a (Finset.mem_insert_self a F)
      have hprev : ∀ r ∈ F, excursionAncestor f r a := by
        intro r hr
        exact excursionAncestor_chain f hf r a t
          (hF r (Finset.mem_insert_of_mem hr)) hat (hmax r hr).le
      have hsum₀ := (ih a hprev).2 (fun r hr => hmax r hr)
      have hsum : (∑ r ∈ F, excursionAncestorCoord f r t) ≤ Function.leftLim f a := by
        calc
          (∑ r ∈ F, excursionAncestorCoord f r t) =
              ∑ r ∈ F, excursionAncestorCoord f r a := by
            apply Finset.sum_congr rfl
            intro r hr
            have hrt := hF r (Finset.mem_insert_of_mem hr)
            simp only [excursionAncestorCoord,
              excursionInf_eq_of_ancestor_chain_aux f hf hrt hat (hmax r hr)]
          _ ≤ Function.leftLim f a := hsum₀
      rw [Finset.sum_insert haF]
      constructor
      · have hinf : excursionInf f a t ≤ f t :=
          excursionInf_le_aux f hf (s := a) (t := t) (u := t) ⟨hat.1, le_rfl⟩
        dsimp only [excursionAncestorCoord] at hsum ⊢
        linarith
      · intro hstrict
        have hinf : excursionInf f a t ≤ Function.leftLim f t :=
          excursionInf_le_leftLim_aux f hf (hstrict a (Finset.mem_insert_self a F))
        dsimp only [excursionAncestorCoord] at hsum ⊢
        linarith

/-- Telescoping above a fixed ancestor also subtracts its initial infimum. -/
theorem sum_excursionAncestorCoord_le_lower_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (a : unitInterval) (F : Finset unitInterval) :
    ∀ (t : unitInterval), excursionAncestor f a t →
      (∀ r ∈ F, a < r ∧ excursionAncestor f r t) →
      (∑ r ∈ F, excursionAncestorCoord f r t) ≤ f t - excursionInf f a t ∧
      (a < t → (∀ r ∈ F, r < t) →
        (∑ r ∈ F, excursionAncestorCoord f r t) ≤
          Function.leftLim f t - excursionInf f a t) := by
  induction F using Finset.induction_on_max with
  | empty =>
      intro t hat hF
      simp only [Finset.sum_empty, sub_nonneg]
      constructor
      · exact excursionInf_le_aux f hf (s := a) (t := t) (u := t) ⟨hat.1, le_rfl⟩
      · intro hatlt hstrict
        exact excursionInf_le_leftLim_aux f hf hatlt
  | @insert b F hmax ih =>
      intro t hat hF
      have hbF : b ∉ F := by
        intro hb
        exact (lt_irrefl b) (hmax b hb)
      have hbt : excursionAncestor f b t := (hF b (Finset.mem_insert_self b F)).2
      have hab : a < b := (hF b (Finset.mem_insert_self b F)).1
      have hprev : ∀ r ∈ F, a < r ∧ excursionAncestor f r b := by
        intro r hr
        have hrt := hF r (Finset.mem_insert_of_mem hr)
        exact ⟨hrt.1, excursionAncestor_chain f hf r b t hrt.2 hbt (hmax r hr).le⟩
      have habanc : excursionAncestor f a b :=
        excursionAncestor_chain f hf a b t hat hbt hab.le
      have hsum₀ := (ih b habanc hprev).2 hab (fun r hr => hmax r hr)
      have hinfEq : excursionInf f a b = excursionInf f a t :=
        (excursionInf_eq_of_ancestor_chain_aux f hf hat hbt hab).symm
      have hsum : (∑ r ∈ F, excursionAncestorCoord f r t) ≤
          Function.leftLim f b - excursionInf f a t := by
        calc
          (∑ r ∈ F, excursionAncestorCoord f r t) =
              ∑ r ∈ F, excursionAncestorCoord f r b := by
            apply Finset.sum_congr rfl
            intro r hr
            have hrt := (hF r (Finset.mem_insert_of_mem hr)).2
            simp only [excursionAncestorCoord,
              excursionInf_eq_of_ancestor_chain_aux f hf hrt hbt (hmax r hr)]
          _ ≤ Function.leftLim f b - excursionInf f a b := hsum₀
          _ = Function.leftLim f b - excursionInf f a t := by rw [hinfEq]
      rw [Finset.sum_insert hbF]
      constructor
      · have hinf : excursionInf f b t ≤ f t :=
          excursionInf_le_aux f hf (s := b) (t := t) (u := t) ⟨hbt.1, le_rfl⟩
        dsimp only [excursionAncestorCoord] at hsum ⊢
        linarith
      · intro hatlt hstrict
        have hinf : excursionInf f b t ≤ Function.leftLim f t :=
          excursionInf_le_leftLim_aux f hf (hstrict b (Finset.mem_insert_self b F))
        dsimp only [excursionAncestorCoord] at hsum ⊢
        linarith

/-- If every sufficiently early value is too large, the terminal value is too large too. -/
theorem exists_path_lt_of_excursionInf_lt_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r t : unitInterval} (hrt : r < t) {b : ℝ} (hb : excursionInf f r t < b) :
    ∃ u : unitInterval, r ≤ u ∧ u < t ∧ f u < b := by
  by_contra! h
  have hnebot : NeBot (𝓝[Iio t] t) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
      (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨r, hrt⟩))]
    exact Set.mem_Iic.mpr le_rfl
  have hbLeft : b ≤ Function.leftLim f t := by
    apply ge_of_tendsto (hx := hnebot) ((isCadlag f).tendsto_nhdsLT_leftLim t)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hrt)] with u hut hru
    exact h u hru.le hut
  have hbInf : b ≤ excursionInf f r t := by
    apply le_excursionInf_aux f hrt.le
    intro u hu
    rcases hu.2.eq_or_lt with hut | hut
    · subst u
      exact hbLeft.trans (hf.2.2.2 t)
    · exact h u hu.1 hut
  exact (not_le_of_gt hb) hbInf

/-- The running infimum after a fixed time is continuous. -/
theorem continuousOn_excursionInf_aux (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (r : unitInterval) : ContinuousOn (excursionInf f r) (Ici r) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hright⟩ := exists_right_oscillation f t (half_pos hε)
  have hright_case (s : unitInterval) (hs : r ≤ s) (hts : t < s)
      (hclose : dist s t < δ) : dist (excursionInf f r s) (excursionInf f r t) < ε := by
    have hreal : (s : ℝ) - t < δ := by
      have hdist : |(s : ℝ) - t| < δ := by
        simpa [Real.dist_eq, Subtype.dist_eq] using hclose
      exact (abs_lt.mp hdist).2
    have hupper : excursionInf f r s ≤ excursionInf f r t :=
      excursionInf_antitone_right_aux f hf ht hts.le
    have hlower : excursionInf f r t - ε / 2 ≤ excursionInf f r s := by
      apply le_excursionInf_aux f (ht.trans hts.le)
      intro u hu
      by_cases hut : u ≤ t
      · have hmin := excursionInf_le_aux f hf (s := r) (t := t) (u := u) ⟨hu.1, hut⟩
        linarith
      · have htu : t ≤ u := le_of_not_ge hut
        have hnut : (u : ℝ) < t + δ := by
          have hus : (u : ℝ) ≤ s := hu.2
          linarith
        have hdist := hright u htu hnut
        rw [Real.dist_eq] at hdist
        have hmin := excursionInf_le_aux f hf (s := r) (t := t) (u := t) ⟨ht, le_rfl⟩
        have habs := (abs_lt.mp hdist).1
        linarith
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hupper)]
    calc
      -(excursionInf f r s - excursionInf f r t) =
          excursionInf f r t - excursionInf f r s := by ring
      _ ≤ ε / 2 := by linarith only [hlower]
      _ < ε := by linarith
  by_cases hrt : r < t
  · obtain ⟨u, hru, hut, hfu⟩ := exists_path_lt_of_excursionInf_lt_aux f hf hrt
      (show excursionInf f r t < excursionInf f r t + ε by linarith)
    refine ⟨min δ ((t : ℝ) - u), lt_min hδ (sub_pos.mpr hut), ?_⟩
    intro s hs hclose
    rcases lt_trichotomy s t with hst | rfl | hts
    · have hreal : (t : ℝ) - s < (t : ℝ) - u := by
        have hdist : |(s : ℝ) - t| < min δ ((t : ℝ) - u) := by
          simpa [Real.dist_eq, Subtype.dist_eq] using hclose
        have hneg := (abs_lt.mp hdist).1
        have hmin := min_le_right δ ((t : ℝ) - u)
        linarith
      have hus : u ≤ s := by
        change (u : ℝ) ≤ s
        linarith only [hreal]
      have hupper : excursionInf f r s ≤ f u :=
        excursionInf_le_aux f hf ⟨hru, hus⟩
      have hlower : excursionInf f r t ≤ excursionInf f r s :=
        excursionInf_antitone_right_aux f hf hs hst.le
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
      linarith
    · simpa only [dist_self] using hε
    · exact hright_case s hs hts (hclose.trans_le (min_le_left _ _))
  · have htr : t ≤ r := le_of_not_gt hrt
    refine ⟨δ, hδ, ?_⟩
    intro s hs hclose
    have hts : t ≤ s := htr.trans hs
    rcases hts.eq_or_lt with heq | hlt
    · have : s = t := heq.symm
      subst s
      simpa only [dist_self] using hε
    · exact hright_case s hs hlt hclose

end BGW.Looptrees
