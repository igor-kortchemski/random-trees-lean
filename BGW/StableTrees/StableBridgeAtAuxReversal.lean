/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.StableTrees.StableBridgeAtAuxPrefix
import all BGW.StableTrees.StableBridgeAtAuxOpen
import all BGW.StableTrees.StableBridgeAtAuxPinning

/-!
# Reversal of arbitrary-endpoint stable bridges

Finite-dimensional reversal follows from public prefix reversal and approximation at the
terminal horizon. Fixed-time continuity is transported from the stable strict prefixes.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal
open BGW.Skorokhod

namespace BGW.StableTrees.StableBridgeAt

private def closedTopRevAt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩

private theorem tendsto_bridgeHorizon_rev : Tendsto bridgeHorizon atTop (𝓝 1) := by
  change Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 1)
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (hpow.comp (tendsto_add_atTop_nat 1))

private theorem continuousAt_top_of_leftLim_eq_rev {f : D 1 ℝ}
    (h : f ⟨1, zero_le_one, le_rfl⟩ = Function.leftLim f ⟨1, zero_le_one, le_rfl⟩) :
    ContinuousAt f ⟨1, zero_le_one, le_rfl⟩ := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous _⟩
  rw [ContinuousWithinAt, h]
  exact (isCadlag f).tendsto_nhdsLT_leftLim _

private theorem continuousAt_of_restrict_rev {f : D 1 ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hta : t < a) (ha1 : a < 1)
    (h : ContinuousAt (restrict ha1.le f) ⟨t, ht, hta.le⟩) :
    ContinuousAt f ⟨t, ht, hta.le.trans ha1.le⟩ := by
  let t0 : Set.Icc (0 : ℝ) 1 := ⟨t, ht, hta.le.trans ha1.le⟩
  change ContinuousAt f t0
  let t' : Set.Icc (0 : ℝ) a := ⟨t, ht, hta.le⟩
  rw [Metric.continuousAt_iff] at h ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := h ε hε
  refine ⟨min δ (a - t), lt_min hδ (sub_pos.mpr hta), ?_⟩
  intro u hu
  have huδ : dist u t0 < δ := hu.trans_le (min_le_left _ _)
  have huAdist : dist u t0 < a - t := hu.trans_le (min_le_right _ _)
  have huA : (u : ℝ) < a := by
    have hu_abs : |(u : ℝ) - t| < a - t := by
      simpa only [t0, Subtype.dist_eq, Real.dist_eq] using huAdist
    linarith [((abs_lt.mp hu_abs).2 : (u : ℝ) - t < a - t)]
  let u' : Set.Icc (0 : ℝ) a := ⟨u, u.2.1, huA.le⟩
  have hu' : dist u' t' < δ := by
    simpa [u', t', t0, Subtype.dist_eq, Real.dist_eq] using huδ
  exact hδf hu'

private theorem ae_continuousAt_of_prefixes_at {θ : ℝ} (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hprefix : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
    (hend : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam)
    (t : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f t := by
  by_cases ht : (t : ℝ) = 1
  · have ht' : t = ⟨1, zero_le_one, le_rfl⟩ := Subtype.ext ht
    subst t
    filter_upwards [hend] with f hf
    exact continuousAt_top_of_leftLim_eq_rev (hf.2.1.trans hf.2.2.symm)
  · have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
    let a : ℝ := (t + 1) / 2
    have hta : (t : ℝ) < a := by dsimp [a]; linarith
    have ha : 0 < a := by dsimp [a]; linarith [t.2.1]
    have ha1 : a < 1 := by dsimp [a]; linarith
    let ta : Set.Icc (0 : ℝ) a := ⟨t, t.2.1, hta.le⟩
    have hstable := ae_continuousAt_stableProcessLaw hθ ha ta
    have hAC : (Q : Measure (D 1 ℝ)).map (restrict ha1.le) ≪
        (stableProcessLaw θ a : Measure (D a ℝ)) := by
      rw [hprefix a ha ha1]
      exact bridgePrefixLaw_absolutelyContinuous θ a ha.le _
    have hpre := ae_of_ae_map (measurable_restrict ha1.le).aemeasurable (hAC.ae_le hstable)
    filter_upwards [hpre] with f hf
    exact continuousAt_of_restrict_rev t.2.1 hta ha1 hf

variable {θ lam : ℝ} {Q : ProbabilityMeasure (D 1 ℝ)}
variable
  (hprefix : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
    (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
      bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
  (hend : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
    f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
      Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam)
  (hcont : ∀ t : Set.Icc (0 : ℝ) 1,
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f t)

private noncomputable def shiftedEval (b : ℝ) (s : Set.Icc (0 : ℝ) 1) (f : D b ℝ) : ℝ :=
  if h : 1 - (s : ℝ) ≤ b then f ⟨b - (1 - s), by linarith [h], by linarith [s.2.2]⟩ else 0

private theorem measurable_shiftedEval (b : ℝ) (s : Set.Icc (0 : ℝ) 1) :
    Measurable (shiftedEval b s) := by
  classical
  unfold shiftedEval
  split_ifs
  · exact measurable_eval _
  · exact measurable_const

private noncomputable def evalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (n : ℕ)
    (f : D 1 ℝ) : s → ℝ := fun i =>
  shiftedEval (bridgeHorizon n) i (restrict (bridgeHorizon_lt_one n).le f)

private noncomputable def reversedEvalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (n : ℕ)
    (f : D 1 ℝ) : s → ℝ := fun i =>
  shiftedEval (bridgeHorizon n) i
    (reverseIncrements (bridgeHorizon_pos n).le (restrict (bridgeHorizon_lt_one n).le f))

private theorem measurable_evalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    Measurable (evalSeq s n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_shiftedEval _ _).comp (measurable_restrict _)

private theorem measurable_reversedEvalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    Measurable (reversedEvalSeq s n) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_shiftedEval _ _).comp
    ((measurable_reverseIncrements _).comp (measurable_restrict _))

include hprefix in
private theorem map_evalSeq_eq_map_reversedEvalSeq (hθ : 1 < θ ∧ θ ≤ 2)
    (s : Finset (Set.Icc (0 : ℝ) 1)) (n : ℕ) :
    (Q).map (evalSeq s n) = (Q).map (reversedEvalSeq s n) := by
  apply ProbabilityMeasure.toMeasure_injective
  let b := bridgeHorizon n
  let G : D b ℝ → s → ℝ := fun g i => shiftedEval b i g
  have hG : Measurable G := Measurable.of_eval fun i => measurable_shiftedEval b i
  change (Q : Measure (D 1 ℝ)).map
      (fun f => G (restrict (bridgeHorizon_lt_one n).le f)) =
    (Q : Measure (D 1 ℝ)).map
      (fun f => G (reverseIncrements (bridgeHorizon_pos n).le
        (restrict (bridgeHorizon_lt_one n).le f)))
  calc
    _ = ((Q : Measure (D 1 ℝ)).map
        (restrict (bridgeHorizon_lt_one n).le)).map G := by
      simpa only [Function.comp_def] using
        (Measure.map_map hG (measurable_restrict (bridgeHorizon_lt_one n).le)).symm
    _ = (bridgePrefixLaw θ lam b (bridgeHorizon_pos n).le
        (stableProcessLaw θ b : Measure (D b ℝ))).map G := by
      rw [hprefix _ (bridgeHorizon_pos n) (bridgeHorizon_lt_one n)]
    _ = (bridgePrefixLaw θ lam b (bridgeHorizon_pos n).le
        (stableProcessLaw θ b : Measure (D b ℝ))).map
          (G ∘ reverseIncrements (bridgeHorizon_pos n).le) := by
      rw [← Measure.map_map hG (measurable_reverseIncrements _),
        map_reverseIncrements_bridgePrefixLaw hθ (bridgeHorizon_pos n)
          (isStableLevyLaw_stableProcessLaw hθ (bridgeHorizon_pos n))]
    _ = ((Q : Measure (D 1 ℝ)).map
        (restrict (bridgeHorizon_lt_one n).le)).map
          (G ∘ reverseIncrements (bridgeHorizon_pos n).le) := by
      rw [hprefix _ (bridgeHorizon_pos n) (bridgeHorizon_lt_one n)]
    _ = _ := by
      simpa only [Function.comp_def] using
        (Measure.map_map (hG.comp (measurable_reverseIncrements _))
          (measurable_restrict (bridgeHorizon_lt_one n).le))

private theorem leftLim_restrict {f : D 1 ℝ} {b t : ℝ} (ht : 0 ≤ t) (htb : t ≤ b)
    (hb1 : b < 1) :
    Function.leftLim (restrict hb1.le f) ⟨t, ht, htb⟩ =
      Function.leftLim f ⟨t, ht, htb.trans hb1.le⟩ := by
  by_cases ht0 : t = 0
  · subst t
    rw [leftLim_eq_of_isBot (f := restrict hb1.le f) (fun u => u.2.1),
      leftLim_eq_of_isBot (f := f) (fun u => u.2.1)]
    rfl
  · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    let tb : Set.Icc (0 : ℝ) b := ⟨t, ht, htb⟩
    let t1 : Set.Icc (0 : ℝ) 1 := ⟨t, ht, htb.trans hb1.le⟩
    let inc : Set.Icc (0 : ℝ) b → Set.Icc (0 : ℝ) 1 := fun u =>
      ⟨u, u.2.1, u.2.2.trans hb1.le⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hleft : Tendsto inc (𝓝[<] tb) (𝓝[<] t1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨tendsto_nhdsWithin_of_tendsto_nhds hinc.continuousAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hu
    let zb : Set.Icc (0 : ℝ) b := ⟨0, le_rfl, htpos.le.trans htb⟩
    have hz : zb < tb := htpos
    let z1 : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, htpos.le.trans (htb.trans hb1.le)⟩
    have hz1 : z1 < t1 := htpos
    have : (𝓝[<] tb).NeBot := nhdsLT_neBot_of_exists_lt ⟨zb, hz⟩
    have : (𝓝[<] t1).NeBot := nhdsLT_neBot_of_exists_lt ⟨z1, hz1⟩
    apply leftLim_eq_of_tendsto
    exact ((isCadlag f).tendsto_nhdsLT_leftLim t1).comp hleft

private noncomputable def shiftedTime (n : ℕ) (s : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 := ⟨max 0 (bridgeHorizon n - (1 - s)), le_max_left _ _, by
      apply max_le zero_le_one
      have hb := (bridgeHorizon_lt_one n).le
      have hs := s.2.1
      have hs1 := s.2.2
      linarith⟩

private theorem tendsto_shiftedTime {s : Set.Icc (0 : ℝ) 1} (hs : 0 < (s : ℝ)) :
    Tendsto (fun n => shiftedTime n s) atTop (𝓝 s) := by
  apply tendsto_subtype_rng.mpr
  have hev : ∀ᶠ n in atTop, 1 - (s : ℝ) ≤ bridgeHorizon n := by
    filter_upwards [tendsto_bridgeHorizon_rev.eventually
      (Ioi_mem_nhds (sub_lt_self 1 hs))] with n hn
    exact hn.le
  have heq : (fun n => (shiftedTime n s : ℝ)) =ᶠ[atTop]
      fun n => bridgeHorizon n - (1 - s) := by
    filter_upwards [hev] with n hn
    simp [shiftedTime, max_eq_right (show 0 ≤ bridgeHorizon n - (1 - s) by linarith)]
  apply (tendsto_congr' heq).2
  simpa using tendsto_bridgeHorizon_rev.sub (tendsto_const_nhds (x := 1 - (s : ℝ)))

private theorem eventually_evalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (f : D 1 ℝ)
    (i : s) (hi : 0 < (i : ℝ)) : ∀ᶠ n in atTop,
      evalSeq s n f i = f (shiftedTime n i) := by
  have hev : ∀ᶠ n in atTop, 1 - (i : ℝ) ≤ bridgeHorizon n := by
    filter_upwards [tendsto_bridgeHorizon_rev.eventually
      (Ioi_mem_nhds (sub_lt_self 1 hi))] with n hn
    exact hn.le
  filter_upwards [hev] with n hn
  have hn' : 0 ≤ bridgeHorizon n - (1 - (i : ℝ)) := by linarith
  simp [evalSeq, shiftedEval, shiftedTime, hn, hn']
  rfl

include hend hcont in
private theorem ae_tendsto_evalSeq
    (s : Finset (Set.Icc (0 : ℝ) 1)) : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      Tendsto (fun n => evalSeq s n f) atTop (𝓝 (fun i => f i)) := by
  have hc : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ∀ i : s, ContinuousAt f i := by
    rw [ae_all_iff]
    exact fun i => hcont i
  filter_upwards [hc, hend] with f hfc he
  rw [tendsto_pi_nhds]
  intro i
  by_cases hi : (i : ℝ) = 0
  · have hi0 : (i : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hi
    have hfi : f i = 0 := by rw [hi0]; exact he.1
    rw [hfi]
    have hev : ∀ n, evalSeq s n f i = 0 := by
      intro n
      have hn : ¬ 1 - (i : ℝ) ≤ bridgeHorizon n := by
        rw [hi]
        simpa using not_le_of_gt (bridgeHorizon_lt_one n)
      change shiftedEval (bridgeHorizon n) i (restrict (bridgeHorizon_lt_one n).le f) = 0
      unfold shiftedEval
      rw [dite_eq_right hn]
    exact (tendsto_congr' (Eventually.of_forall hev)).2 tendsto_const_nhds
  · have hipos : 0 < (i : ℝ) := lt_of_le_of_ne i.val.2.1 (Ne.symm hi)
    exact (tendsto_congr' (eventually_evalSeq s f i hipos)).2
      ((hfc i).tendsto.comp (tendsto_shiftedTime hipos))

private noncomputable def horizonTime (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨bridgeHorizon n, (bridgeHorizon_pos n).le, (bridgeHorizon_lt_one n).le⟩

private noncomputable def reverseTime (s : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨1 - s, by linarith [s.2.2], by linarith [s.2.1]⟩

private theorem tendsto_horizonTime : Tendsto horizonTime atTop (𝓝 closedTopRevAt) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_bridgeHorizon_rev

private theorem reversedEvalSeq_apply_of_le (s : Finset (Set.Icc (0 : ℝ) 1)) (f : D 1 ℝ)
    (i : s) (n : ℕ) (hn : 1 - (i : ℝ) ≤ bridgeHorizon n) :
    reversedEvalSeq s n f i = f (horizonTime n) - Function.leftLim f (reverseTime i) := by
  change shiftedEval (bridgeHorizon n) i
    (reverseIncrements (bridgeHorizon_pos n).le (restrict (bridgeHorizon_lt_one n).le f)) = _
  unfold shiftedEval
  rw [dite_eq_left hn, reverseIncrements_apply]
  change f (horizonTime n) - Function.leftLim (restrict (bridgeHorizon_lt_one n).le f)
    ⟨bridgeHorizon n - (bridgeHorizon n - (1 - (i : ℝ))),
      by linarith [i.val.2.2], by linarith [i.val.2.1]⟩ = _
  rw [show (⟨bridgeHorizon n - (bridgeHorizon n - (1 - (i : ℝ))),
      by linarith [i.val.2.2], by linarith [i.val.2.1]⟩ : Set.Icc (0 : ℝ) (bridgeHorizon n)) =
      ⟨1 - (i : ℝ), by linarith [i.val.2.2], hn⟩ by
    apply Subtype.ext
    dsimp
    ring]
  exact congrArg (fun x => f (horizonTime n) - x)
    (leftLim_restrict (f := f) (by linarith [i.val.2.2]) hn (bridgeHorizon_lt_one n))

private theorem eventually_reversedEvalSeq (s : Finset (Set.Icc (0 : ℝ) 1)) (f : D 1 ℝ)
    (i : s) (hi : 0 < (i : ℝ)) : ∀ᶠ n in atTop,
      reversedEvalSeq s n f i = f (horizonTime n) - Function.leftLim f (reverseTime i) := by
  have hev : ∀ᶠ n in atTop, 1 - (i : ℝ) ≤ bridgeHorizon n := by
    filter_upwards [tendsto_bridgeHorizon_rev.eventually
      (Ioi_mem_nhds (sub_lt_self 1 hi))] with n hn
    exact hn.le
  filter_upwards [hev] with n hn
  exact reversedEvalSeq_apply_of_le s f i n hn

include hend in
private theorem ae_tendsto_reversedEvalSeq
    (s : Finset (Set.Icc (0 : ℝ) 1)) : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      Tendsto (fun n => reversedEvalSeq s n f) atTop
        (𝓝 (fun i => reverseIncrements zero_le_one f i)) := by
  filter_upwards [hend] with f he
  have hct : ContinuousAt f closedTopRevAt :=
    continuousAt_top_of_leftLim_eq_rev (he.2.1.trans he.2.2.symm)
  have htop : Tendsto (fun n => f (horizonTime n)) atTop (𝓝 lam) := by
    have h := hct.tendsto.comp tendsto_horizonTime
    have he1 : f closedTopRevAt = lam := he.2.1
    rw [he1] at h
    exact h
  rw [tendsto_pi_nhds]
  intro i
  by_cases hi : (i : ℝ) = 0
  · have hi0 : (i : Set.Icc (0 : ℝ) 1) = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hi
    have hri : reverseIncrements zero_le_one f i = 0 := by
      rw [hi0, reverseIncrements_apply]
      simp only [sub_zero]
      rw [he.2.1, he.2.2, sub_self]
    rw [hri]
    have hev : ∀ n, reversedEvalSeq s n f i = 0 := by
      intro n
      have hn : ¬ 1 - (i : ℝ) ≤ bridgeHorizon n := by
        rw [hi]
        simpa using not_le_of_gt (bridgeHorizon_lt_one n)
      change shiftedEval (bridgeHorizon n) i
        (reverseIncrements (bridgeHorizon_pos n).le (restrict (bridgeHorizon_lt_one n).le f)) = 0
      unfold shiftedEval
      rw [dite_eq_right hn]
    exact (tendsto_congr' (Eventually.of_forall hev)).2 tendsto_const_nhds
  · have hipos : 0 < (i : ℝ) := lt_of_le_of_ne i.val.2.1 (Ne.symm hi)
    apply (tendsto_congr' (eventually_reversedEvalSeq s f i hipos)).2
    simpa [reverseIncrements_apply, reverseTime, he.2.1] using
      htop.sub (tendsto_const_nhds (x := Function.leftLim f (reverseTime i)))

include hprefix hend hcont in
private theorem map_reverse_finiteDimensionalAt (hθ : 1 < θ ∧ θ ≤ 2)
    (s : Finset (Set.Icc (0 : ℝ) 1)) :
    (Q).map (fun f : D 1 ℝ => fun i : s => f i) =
      (Q).map (fun f : D 1 ℝ => fun i : s => reverseIncrements zero_le_one f i) := by
  let original : D 1 ℝ → s → ℝ := fun f i => f i
  let reversed : D 1 ℝ → s → ℝ := fun f i => reverseIncrements zero_le_one f i
  change (Q).map original = (Q).map reversed
  have horiginal : Measurable original := by
    dsimp only [original]
    exact Measurable.of_eval fun i => measurable_eval i.val
  have hreversed : Measurable reversed := by
    dsimp only [reversed]
    exact Measurable.of_eval fun i =>
      (measurable_eval (i : Set.Icc (0 : ℝ) 1)).comp
        (measurable_reverseIncrements zero_le_one)
  have hg : Tendsto (fun n => (Q).map (evalSeq s n)) atTop
      (𝓝 ((Q).map original)) := by
    exact tendsto_probabilityMeasure_map_of_ae_tendsto (Q)
      (fun n => measurable_evalSeq s n) horiginal (ae_tendsto_evalSeq hend hcont s)
  have hh : Tendsto (fun n => (Q).map (reversedEvalSeq s n)) atTop
      (𝓝 ((Q).map reversed)) := by
    exact tendsto_probabilityMeasure_map_of_ae_tendsto (Q)
      (fun n => measurable_reversedEvalSeq s n) hreversed (ae_tendsto_reversedEvalSeq hend s)
  have hh' : Tendsto (fun n => (Q).map (evalSeq s n)) atTop
      (𝓝 ((Q).map reversed)) := by
    simpa only [map_evalSeq_eq_map_reversedEvalSeq hprefix hθ s] using hh
  exact tendsto_nhds_unique hg hh'

include hprefix hend hcont in
/-- **Reversal invariance under endpoint-relative reversal.** -/
private theorem map_reverse_of_prefixes_at (hθ : 1 < θ ∧ θ ≤ 2) :
    (Q : Measure (D 1 ℝ)).map (reverseIncrements zero_le_one) =
      (Q : Measure (D 1 ℝ)) := by
  have hprob : (Q).map (reverseIncrements zero_le_one) = Q := by
    apply ext_of_finiteDimensional dense_univ zero_le_one (mem_univ _)
    intro s _hs
    let ev : D 1 ℝ → s → ℝ := fun f i => f i
    let revEv : D 1 ℝ → s → ℝ := fun f i => reverseIncrements zero_le_one f i
    have hev : Measurable ev := by
      dsimp only [ev]
      exact Measurable.of_eval fun i => measurable_eval i.val
    calc
      ((Q).map (reverseIncrements zero_le_one)).map ev = (Q).map revEv := by
        apply ProbabilityMeasure.toMeasure_injective
        change ((Q : Measure (D 1 ℝ)).map (reverseIncrements zero_le_one)).map ev =
          (Q : Measure (D 1 ℝ)).map revEv
        rw [Measure.map_map hev (measurable_reverseIncrements zero_le_one)]
        rfl
      _ = (Q).map ev := (map_reverse_finiteDimensionalAt hprefix hend hcont hθ s).symm
  exact congrArg (fun Q : ProbabilityMeasure (D 1 ℝ) => (Q : Measure (D 1 ℝ))) hprob



private theorem map_reverse_at (hθ : 1 < θ ∧ θ ≤ 2) (lam : ℝ)
    {Q : ProbabilityMeasure (D 1 ℝ)}
    (hprefix : ∀ a : ℝ, ∀ ha : 0 < a, ∀ ha1 : a < 1,
      (Q : Measure (D 1 ℝ)).map (restrict (E := ℝ) ha1.le) =
        bridgePrefixLaw θ lam a ha.le (stableProcessLaw θ a : Measure (D a ℝ)))
    (hend : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      f ⟨0, le_rfl, zero_le_one⟩ = 0 ∧ f ⟨1, zero_le_one, le_rfl⟩ = lam ∧
        Function.leftLim f ⟨1, zero_le_one, le_rfl⟩ = lam) :
    (Q : Measure (D 1 ℝ)).map (reverseIncrements zero_le_one) = (Q : Measure (D 1 ℝ)) := by
  exact map_reverse_of_prefixes_at hprefix hend
    (ae_continuousAt_of_prefixes_at hθ lam hprefix hend) hθ

end BGW.StableTrees.StableBridgeAt
