/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericAttachedForestAuxPath
public import BGW.LocallyFinite.NongenericAttachedForestAuxConditioning
public import BGW.Skorokhod.Prefix
import BGW.LocallyFinite.NongenericAttachedForestAuxReverse
import BGW.Skorokhod.Postcomp
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Terminal oscillation of the attached-size path

Mirroring turns a final increment into an initial increment, up to one mesh interval in the
linear drift. The initial oscillation is controlled by weak convergence on short prefixes.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal
open BGW.Skorokhod
open BGW.Looptrees (finiteTreeOrLeaf measurable_finiteTreeOrLeaf)
open BGW.StableTrees.LeafConditioning (finiteTreeEvent)

noncomputable section

/-- The finite decoder has a discrete measurable range. -/
local instance endpointTreeMeasurableSpace :
    MeasurableSpace PlaneTree := ⊤

/-- Singletons are measurable in the finite decoder's range. -/
local instance endpointTreeMeasurableSingletonClass :
    MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

private def supAbs {T : ℝ} (f : D T ℝ) : ℝ := ⨆ s, |f s|

private lemma continuous_supAbs {T : ℝ} (hT : 0 ≤ T) :
    Continuous (supAbs (T := T)) :=
  (lipschitzWith_one_iSup hT).continuous.comp
    (D.continuous_postcomp (⟨abs, continuous_abs⟩ : C(ℝ, ℝ)))

private lemma abs_le_supAbs {T : ℝ} (f : D T ℝ) (s : Icc (0 : ℝ) T) :
    |f s| ≤ supAbs f := by
  apply le_ciSup (f := fun t : Icc (0 : ℝ) T => |f t|)
  let z : D T ℝ := ⟨fun _ => 0, IsCadlag.const⟩
  simpa only [Real.dist_eq, coe_mk, z, sub_zero] using
    bddAbove_range_dist f z (OrderIso.refl _)

private lemma attachedSizeSum_eq_list (t : PlaneTree) (j : ℕ) :
    attachedSizeSum t j = ((t.attachedForest.map PlaneTree.size).take j).sum := by
  simp only [attachedSizeSum, PlaneForest.size, List.map_take]

private lemma terminal_distance_le {γ b a w : ℝ} (hg : 0 < γ) (hb : 0 < b)
    (haw : w = 2 * (1 - a)) (hw : w ≤ 1) (t : PlaneTree)
    (ht : t.maximalVertices.card = 1) (hd : 0 < t.maxDegree)
    (hgrid : 1 / (t.maxDegree : ℝ) ≤ 1 - a) (s : Icc (0 : ℝ) 1)
    (hs : a ≤ (s : ℝ)) :
    dist (attachedSizeProcess γ b t ⟨1, zero_le_one, le_rfl⟩)
      (attachedSizeProcess γ b t s) ≤
      supAbs (restrict hw (attachedSizeProcess γ b t.mirror)) + 1 / (γ * b) := by
  let xs := t.attachedForest.map PlaneTree.size
  have hlen : xs.length = t.maxDegree := by
    simp only [xs, List.length_map, PlaneTree.length_attachedForest]
  have hmirror := attachedForest_sizes_mirror t ht
  have hmdeg : t.mirror.maxDegree = t.maxDegree := by
    simpa only [List.length_map, List.length_reverse, PlaneTree.length_attachedForest] using
      congrArg List.length hmirror
  obtain ⟨r, hr, hbound⟩ := terminal_reversal_bound xs γ b a s hg hb
    (by simpa only [hlen] using hd) s.2.1 s.2.2 hs (by simpa only [hlen] using hgrid)
  have hrw : (r : ℝ) ≤ w := by rwa [haw]
  have hev : |attachedSizeProcess γ b t.mirror r| ≤
      supAbs (restrict hw (attachedSizeProcess γ b t.mirror)) :=
    abs_le_supAbs (restrict hw (attachedSizeProcess γ b t.mirror)) ⟨r, r.2.1, hrw⟩
  have hle :
      dist (attachedSizeProcess γ b t ⟨1, zero_le_one, le_rfl⟩)
        (attachedSizeProcess γ b t s) ≤
        |attachedSizeProcess γ b t.mirror r| + 1 / (γ * b) := by
    simp only [Real.dist_eq, attachedSizeProcess_apply, attachedSizeSum_eq_list, hmdeg, hmirror,
      mul_one, Nat.floor_natCast, ← hlen]
    simpa only [xs, List.take_length] using hbound
  linarith

private lemma real_limsup_closed_le {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : Tendsto P atTop (𝓝 Q)) {S : Set E} (hS : IsClosed S) :
    limsup (fun n => (P n : Measure E).real S) atTop ≤ (Q : Measure E).real S := by
  have hb : ∀ᶠ n : ℕ in atTop, (P n : Measure E) S ≤ (1 : ℝ≥0) :=
    .of_forall fun _ => by simpa only [ENNReal.coe_one] using prob_le_one
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hS
  rw [← ENNReal.ofReal_limsup_toReal hb] at hle
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hle

private lemma tendsto_limit_head {Q : ProbabilityMeasure (D 1 ℝ)} {w : ℕ → ℝ}
    (hw₀ : ∀ k, 0 ≤ w k) (hw₁ : ∀ k, w k ≤ 1) (hw : Tendsto w atTop (𝓝 0))
    (hcont : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f ⟨0, le_rfl, zero_le_one⟩)
    (hstart : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), f ⟨0, le_rfl, zero_le_one⟩ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (Q : Measure (D 1 ℝ)).real
      {f | ε ≤ supAbs (restrict (hw₁ k) f)}) atTop (𝓝 0) := by
  let S (k : ℕ) : Set (D 1 ℝ) := {f | ε ≤ supAbs (restrict (hw₁ k) f)}
  have hm (k : ℕ) : MeasurableSet (S k) :=
    measurableSet_le measurable_const ((continuous_supAbs (hw₀ k)).measurable.comp
      (measurable_restrict_of_nonneg (hw₀ k) (hw₁ k)))
  have ht : Tendsto (fun k => (Q : Measure (D 1 ℝ)) (S k)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := (Q : Measure (D 1 ℝ)))]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
      MeasurableSet.empty hm
    filter_upwards [hcont, hstart] with f hf hzero
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hf (ε / 2) (by positivity)
    filter_upwards [(tendsto_order.mp hw).2 δ hδ] with k hk
    simp only [Set.mem_empty_iff_false, iff_false]
    change ¬ ε ≤ supAbs (restrict (hw₁ k) f)
    apply not_le_of_gt
    have : Nonempty (Icc (0 : ℝ) (w k)) := ⟨⟨0, le_rfl, hw₀ k⟩⟩
    have hsup : supAbs (restrict (hw₁ k) f) ≤ ε / 2 := by
      unfold supAbs
      apply ciSup_le
      intro s
      let u : Icc (0 : ℝ) 1 := ⟨s, s.2.1, s.2.2.trans (hw₁ k)⟩
      have hu : dist u (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg u.2.1]
        exact s.2.2.trans_lt hk
      change |f u| ≤ ε / 2
      simpa only [Real.dist_eq, hzero, sub_zero] using (hclose hu).le
    exact hsup.trans_lt (half_lt_self hε)
  simpa only [Measure.real, S, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht

/-- The proper-prefix laws determine the full J1 limit once the final fluctuations have
been bounded by the mirrored initial fluctuations. -/
lemma tendsto_full_of_reversed_prefix {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ : ℝ} {L : ℝ → ℝ} {b : ℕ → ℝ} (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hg : 0 < γ)
    (hn : ∀ᶠ n in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0)
    (hb : Tendsto b atTop atTop) {Q : ProbabilityMeasure (D 1 ℝ)}
    (hpre : ∀ a : ℝ, 0 < a → ∀ ha : a < 1,
      Tendsto (fun n => (conditionedProbability μ n).map (fun T =>
        restrict ha.le (attachedSizeProcess γ (b n) (finiteTreeOrLeaf T)))) atTop
        (𝓝 (Q.map (restrict ha.le))))
    (hcont₀ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f ⟨0, le_rfl, zero_le_one⟩)
    (hstart : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), f ⟨0, le_rfl, zero_le_one⟩ = 0)
    (hcont₁ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt f ⟨1, zero_le_one, le_rfl⟩) :
    Tendsto (fun n => (conditionedProbability μ n).map (fun T =>
      attachedSizeProcess γ (b n) (finiteTreeOrLeaf T))) atTop (𝓝 Q) := by
  let P := conditionedProbability μ
  let Y := fun n T => attachedSizeProcess γ (b n) (finiteTreeOrLeaf T)
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_of_countable (attachedSizeProcess γ (b n))).comp measurable_finiteTreeOrLeaf
  let w : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1 + 1)
  let a : ℕ → ℝ := fun k => 1 - w k / 2
  have hw₀ (k : ℕ) : 0 < w k := by dsimp [w]; positivity
  have hw₁ (k : ℕ) : w k < 1 := by
    apply (div_lt_one (by positivity)).mpr
    change (1 : ℝ) < (k : ℝ) + 1 + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have ha₀ (k : ℕ) : 0 < a k := by dsimp [a]; linarith [hw₁ k]
  have ha₁ (k : ℕ) : a k < 1 := by dsimp [a]; linarith [hw₀ k]
  have haw (k : ℕ) : w k = 2 * (1 - a k) := by dsimp [a]; ring
  have hw : Tendsto w atTop (𝓝 0) := by
    simpa only [w, Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [a, zero_div, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (hw.div_const 2)
  refine tendsto_of_tendsto_restrict_of_oscillation P hY one_pos
    (fun k => (ha₀ k).le) ha₁ ha (fun k => hpre _ (ha₀ k) (ha₁ k)) hcont₁ ?_
  intro ε hε
  let G (k : ℕ) : Set (D (w k) ℝ) := {f | ε / 4 ≤ supAbs f}
  have hG (k : ℕ) : IsClosed (G k) := isClosed_le continuous_const
    (continuous_supAbs (hw₀ k).le)
  let H (k n : ℕ) : Set Tree := {T | restrict (hw₁ k).le (Y n T) ∈ G k}
  let U : Set Tree := {T | (finiteTreeOrLeaf T).maximalVertices.card = 1}
  let E (n : ℕ) : Set Tree := {T | 1 / 2 < |((finiteTreeOrLeaf T).maxDegree : ℝ) /
    (⌊γ * (n : ℝ)⌋₊ : ℕ) - 1|}
  have hU : MeasurableSet U :=
    (Set.to_countable {t : PlaneTree | t.maximalVertices.card = 1}).measurableSet.preimage
      measurable_finiteTreeOrLeaf
  have hUlim : Tendsto (fun n => (P n : Measure Tree).real Uᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [hn] with n hn₀
    rw [measureReal_compl hU, probReal_univ]
    change _ = 1 - (P n : Measure Tree).real {T | (finiteTreeOrLeaf T).maximalVertices.card = 1}
    rw [conditionedProbability_decode_real μ hn₀ (fun t => t.maximalVertices.card = 1)]
  have hElim : Tendsto (fun n => (P n : Measure Tree).real (E n)) atTop (𝓝 0) :=
    tendsto_degree_clock_error h hγ hg hn (by norm_num)
  have hN : Tendsto (fun n : ℕ => ⌊γ * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hg)
  let O (k n : ℕ) : Set Tree := {T | ε <
    ⨆ s : {s : Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
      dist (Y n T s) (Y n T ⟨a k, (ha₀ k).le, (ha₁ k).le⟩)}
  have hle (k : ℕ) : ∀ᶠ n in atTop, (P n : Measure Tree).real (O k n) ≤
      (P n : Measure Tree).real (H k n) +
        ((P n : Measure Tree).real Uᶜ + (P n : Measure Tree).real (E n)) := by
    have hgrid := (tendsto_natCast_atTop_atTop.comp hN).eventually_ge_atTop (2 / (1 - a k))
    have hround := hb.eventually_gt_atTop (max 0 (4 / (ε * γ)))
    filter_upwards [hn, hgrid, hround, hN.eventually_gt_atTop 0] with n hn₀ hgrid hround hN₀
    have hb₀ : 0 < b n := (le_max_left _ _).trans_lt hround
    have hbε : 1 / (γ * b n) ≤ ε / 4 := by
      apply (div_le_iff₀ (mul_pos hg hb₀)).mpr
      have hlarge := (div_lt_iff₀ (mul_pos hε hg)).mp ((le_max_right _ _).trans_lt hround)
      nlinarith
    let Hm : Set Tree := {T | restrict (hw₁ k).le
      (attachedSizeProcess γ (b n) (finiteTreeOrLeaf T).mirror) ∈ G k}
    have hHm : (P n : Measure Tree).real Hm = (P n : Measure Tree).real (H k n) := by
      let R : PlaneTree → Prop := fun t =>
        restrict (hw₁ k).le (attachedSizeProcess γ (b n) t) ∈ G k
      calc
        _ = ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent fun t => R t.mirror) :=
          conditionedProbability_decode_real μ hn₀ (fun t => R t.mirror)
        _ = ((bienaymeLaw μ)[|sizeEvent n]).real (finiteTreeEvent R) :=
          cond_sizeEvent_finiteTreeEvent_mirror μ n R
        _ = _ := (conditionedProbability_decode_real μ hn₀ R).symm
    calc
      (P n : Measure Tree).real (O k n) ≤ (P n : Measure Tree).real (Hm ∪ (Uᶜ ∪ E n)) := by
        apply measureReal_mono (h₂ := measure_ne_top _ _)
        intro T hT
        by_contra! ht
        have hmem : T ∈ U := by
          by_contra hnot
          exact ht (Or.inr (Or.inl hnot))
        have hdErr :
            |((finiteTreeOrLeaf T).maxDegree : ℝ) / (⌊γ * (n : ℝ)⌋₊ : ℕ) - 1| ≤ 1 / 2 :=
          le_of_not_gt (fun hh => ht (Or.inr (Or.inr hh)))
        have hhead : supAbs (restrict (hw₁ k).le
            (attachedSizeProcess γ (b n) (finiteTreeOrLeaf T).mirror)) < ε / 4 :=
          lt_of_not_ge (fun hh => ht (Or.inl hh))
        let t := finiteTreeOrLeaf T
        have hNreal : 0 < ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) := Nat.cast_pos.mpr hN₀
        have hd : ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / 2 ≤ (t.maxDegree : ℝ) := by
          have hhalf : 1 / 2 ≤ (t.maxDegree : ℝ) / (⌊γ * (n : ℝ)⌋₊ : ℕ) := by
            linarith [(abs_le.mp hdErr).1]
          linarith [(le_div_iff₀ hNreal).mp hhalf]
        have hd₀ : 0 < t.maxDegree := Nat.cast_pos.mp ((half_pos hNreal).trans_le hd)
        have hds : 1 / (t.maxDegree : ℝ) ≤ 1 - a k := by
          apply (div_le_iff₀ (Nat.cast_pos.mpr hd₀)).mpr
          have hap : 0 < 1 - a k := sub_pos.mpr (ha₁ k)
          have hh : (2 : ℝ) ≤ ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) * (1 - a k) :=
            (div_le_iff₀ hap).mp hgrid
          calc
            1 ≤ ((⌊γ * (n : ℝ)⌋₊ : ℕ) : ℝ) / 2 * (1 - a k) := by linarith only [hh]
            _ ≤ (t.maxDegree : ℝ) * (1 - a k) := mul_le_mul_of_nonneg_right hd hap.le
            _ = _ := mul_comm _ _
        have hof (s : Icc (0 : ℝ) 1) (hs : a k ≤ (s : ℝ)) :
            dist (Y n T ⟨1, zero_le_one, le_rfl⟩) (Y n T s) ≤ ε / 2 :=
          (terminal_distance_le hg hb₀ (haw k) (hw₁ k).le t hmem hd₀ hds s hs).trans
            (by linarith)
        have : Nonempty {s : Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)} :=
          ⟨⟨⟨a k, (ha₀ k).le, (ha₁ k).le⟩, le_rfl⟩⟩
        change ε < ⨆ s : {s : Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)},
          dist (Y n T s) (Y n T ⟨a k, (ha₀ k).le, (ha₁ k).le⟩) at hT
        refine (not_lt_of_ge (ciSup_le (f := fun
          s : {s : Icc (0 : ℝ) 1 // a k ≤ (s : ℝ)} =>
          dist (Y n T s) (Y n T ⟨a k, (ha₀ k).le, (ha₁ k).le⟩)) ?_)) hT
        intro s
        have ht₁ := hof s.1 s.2
        have ht₂ := hof ⟨a k, (ha₀ k).le, (ha₁ k).le⟩ le_rfl
        exact (dist_triangle_left _ _ _).trans (by linarith)
      _ ≤ (P n : Measure Tree).real (H k n) +
          ((P n : Measure Tree).real Uᶜ + (P n : Measure Tree).real (E n)) :=
        (measureReal_union_le _ _).trans (by
          rw [hHm]
          exact add_le_add_right (measureReal_union_le _ _) _)
  have hport (k : ℕ) : limsup (fun n => (P n : Measure Tree).real (H k n)) atTop ≤
      (Q : Measure (D 1 ℝ)).real {f | ε / 4 ≤ supAbs (restrict (hw₁ k).le f)} := by
    have h₁ (n : ℕ) : (P n : Measure Tree).real (H k n) =
        ((P n).map (restrict (hw₁ k).le ∘ Y n) : Measure (D (w k) ℝ)).real (G k) := by
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply
        ((measurable_restrict_of_nonneg (hw₀ k).le (hw₁ k).le).comp (hY n))
        (hG k).measurableSet]
      rfl
    have h₂ : (Q : Measure (D 1 ℝ)).real {f | ε / 4 ≤ supAbs (restrict (hw₁ k).le f)} =
        (Q.map (restrict (hw₁ k).le) : Measure (D (w k) ℝ)).real (G k) := by
      rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply
        (measurable_restrict_of_nonneg (hw₀ k).le (hw₁ k).le) (hG k).measurableSet]
      rfl
    simp only [h₁, h₂]
    exact real_limsup_closed_le (hpre _ (hw₀ k) (hw₁ k)) (hG k)
  refine squeeze_zero (fun k => le_limsup_of_frequently_le
    (.of_forall fun _ => measureReal_nonneg)
    (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩))
    (fun k => ?_) (tendsto_limit_head (fun k => (hw₀ k).le) (fun k => (hw₁ k).le)
      hw hcont₀ hstart (show 0 < ε / 4 by positivity))
  change limsup (fun n => (P n : Measure Tree).real (O k n)) atTop ≤ _
  have hB : Tendsto (fun n => (P n : Measure Tree).real Uᶜ +
      (P n : Measure Tree).real (E n)) atTop (𝓝 0) := by simpa using hUlim.add hElim
  have hsum (n : ℕ) : (P n : Measure Tree).real (H k n) +
      ((P n : Measure Tree).real Uᶜ + (P n : Measure Tree).real (E n)) ≤ 3 := by
    have h₁ : (P n : Measure Tree).real (H k n) ≤ 1 := measureReal_le_one
    have h₂ : (P n : Measure Tree).real Uᶜ ≤ 1 := measureReal_le_one
    have h₃ : (P n : Measure Tree).real (E n) ≤ 1 := measureReal_le_one
    linarith
  refine (limsup_le_limsup (hle k)
    (isCoboundedUnder_le_of_le atTop fun _ => measureReal_nonneg)
    (isBoundedUnder_of ⟨3, hsum⟩)).trans ?_
  calc
    _ ≤ limsup (fun n => (P n : Measure Tree).real (H k n)) atTop +
        limsup (fun n => (P n : Measure Tree).real Uᶜ +
          (P n : Measure Tree).real (E n)) atTop :=
      limsup_add_le (isBoundedUnder_of ⟨0, fun _ => measureReal_nonneg⟩)
        (isBoundedUnder_of ⟨1, fun _ => measureReal_le_one⟩)
        (isCoboundedUnder_le_of_le atTop fun _ => add_nonneg measureReal_nonneg measureReal_nonneg)
        (isBoundedUnder_of ⟨2, fun n => by
          have h₁ : (P n : Measure Tree).real Uᶜ ≤ 1 := measureReal_le_one
          have h₂ : (P n : Measure Tree).real (E n) ≤ 1 := measureReal_le_one
          linarith⟩)
    _ ≤ _ := by rw [hB.limsup_eq, add_zero]; exact hport k

end

end BGW.LocallyFinite.NongenericAttachedForest
