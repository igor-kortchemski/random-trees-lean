/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.LocallyFinite.NongenericHeightAuxWalk
public import BGW.LocallyFinite.NongenericHeightAuxExtrema
public import BGW.LocallyFinite.NongenericHeightAuxMirror

/-! Whole-tree height estimates from the attached iid forest. -/

@[expose] public section

namespace BGW.LocallyFinite.NongenericHeight

open MeasureTheory Filter ProbabilityTheory BGW.PlaneTree
open BGW.StableTrees.LeafConditioning (finiteTreeEvent measurableSet_finiteTreeEvent)
open scoped Topology

noncomputable section

/-- Local discrete measurable structure for optional finite-tree slots. -/
local instance : MeasurableSpace (Option PlaneTree) := ⊤
local instance : MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} {L : ℝ → ℝ}

lemma finiteTreeEvent_eq_image (Q : PlaneTree → Prop) :
    finiteTreeEvent Q = PlaneTree.toLocallyFinite '' {t | Q t} := by
  ext T
  simp only [finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_image]
  exact exists_congr fun _ => and_comm

private lemma finiteTreeEvent_mono {Q R : PlaneTree → Prop} (h : ∀ t, Q t → R t) :
    finiteTreeEvent Q ⊆ finiteTreeEvent R := by
  rintro _ ⟨t, rfl, ht⟩
  exact ⟨t, rfl, h t ht⟩

private lemma prefix_real (n k : ℕ) (A : Set (Fin k → Option PlaneTree)) :
    ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => attachedTreePrefix t k ∈ A) =
      (attachedTreePrefixLaw μ n k).real A := by
  rw [finiteTreeEvent_eq_image, measureReal_def, measureReal_def,
    attachedTreePrefixLaw_apply]

private lemma eventually_height_lower (h : IsNongenericLaw μ θ L) {γ m ε : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : m = 1 - γ) (hγ0 : 0 < γ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => (t.treeHeight : ℝ) < Real.log n / -Real.log m - R) ≤ ε := by
  obtain ⟨R, hR, hiid⟩ := eventually_iid_lower_height h hm hγ0 (show 0 < ε / 2 by positivity)
  have hTV := nongeneric_attachedTreePrefix_tvDist h (hm.trans hγ)
    (η := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hiid, hTV.eventually_le_const (show 0 < ε / 2 by positivity)] with n hi htv
  let a := Real.log n / -Real.log m
  let b := ⌈a - R⌉₊
  let k := attachedForestCutoff γ (1 / 2) n
  let A := (tallSlots k 1 b)ᶜ
  have hsub : (finiteTreeEvent fun t => (t.treeHeight : ℝ) < a - R) ⊆
      (finiteTreeEvent fun t => attachedTreePrefix t k ∈ A) := by
    apply finiteTreeEvent_mono
    rintro t ht ⟨slot, s, hs⟩
    have hchild := attachedChild_height_add_le (hs 0).1
    have hle : b ≤ t.treeHeight := (hs 0).2.trans (by omega)
    exact ht.not_ge ((Nat.le_ceil (a - R)).trans (by exact_mod_cast hle))
  refine (measureReal_mono hsub).trans ?_
  rw [prefix_real]
  have hle := measureReal_le_add_tv (attachedTreePrefixLaw μ n k)
    (iidAttachedTreeLaw μ k) A MeasurableSet.of_discrete
  change (iidAttachedTreeLaw μ k).real A ≤ ε / 2 at hi
  change tvDist (attachedTreePrefixLaw μ n k) (iidAttachedTreeLaw μ k) ≤ ε / 2 at htv
  linarith

private lemma eventually_degree_le_twice_cutoff (h : IsNongenericLaw μ θ L)
    {γ : ℝ} (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) (hγ0 : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => 2 * attachedForestCutoff γ (2 / 3) n < t.maxDegree) ≤ ε := by
  have hT := nongeneric_maxDegree_div_tendsto h hγ (ε := (1 / 4 : ℝ)) (by norm_num)
  have hN : Tendsto (fun n : ℕ => γ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hγ0
  filter_upwards [hT.eventually_le_const hε, hN.eventually_ge_atTop 24] with n hεn hNn
  refine (measureReal_mono (finiteTreeEvent_mono ?_)).trans hεn
  intro t ht
  have hd : 0 < γ * (n : ℝ) := by linarith
  have hfloor := Nat.sub_one_lt_floor (γ * (2 / 3) * (n : ℝ))
  have htR : (2 : ℝ) * attachedForestCutoff γ (2 / 3) n < t.maxDegree := by exact_mod_cast ht
  change γ * (2 / 3) * (n : ℝ) - 1 < (attachedForestCutoff γ (2 / 3) n : ℝ) at hfloor
  have hb : (1 / 4 : ℝ) + 1 < (t.maxDegree : ℝ) / (γ * (n : ℝ)) := by
    rw [lt_div_iff₀ hd]
    linarith
  exact (by linarith : (1 / 4 : ℝ) < (t.maxDegree : ℝ) / (γ * n) - 1).trans_le (le_abs_self _)

private lemma eventually_height_upper (h : IsNongenericLaw μ θ L) {γ m ε : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : m = 1 - γ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => Real.log n / -Real.log m + R < (t.treeHeight : ℝ)) ≤ ε := by
  let δ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hm0 := hm ▸ h.mean_pos
  have hm1 := hm ▸ h.mean_lt_one
  obtain ⟨K, hrest⟩ := outside_fringe_eventually_small h hδ
  have hγη : γ * (2 / 3 : ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right hγ1 (by norm_num)).trans (by norm_num)
  obtain ⟨R, hR, hiid⟩ := eventually_iid_upper_height h hm hγ0.le
    (by norm_num : (0 : ℝ) ≤ 2 / 3) hγη hδ
  have hTV := nongeneric_attachedTreePrefix_tvDist h (hm.trans hγ)
    (η := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hdegree := eventually_degree_le_twice_cutoff h (hm.trans hγ) hγ0 hδ
  have huniq :
      Tendsto (fun n : ℕ => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteTreeEvent fun t => t.maximalVertices.card = 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
  refine ⟨R + K + 1, by positivity, ?_⟩
  filter_upwards [hrest, hiid, hTV.eventually_le_const hδ, hdegree,
    huniq.eventually_le_const hδ, (log_center_tendsto hm0 hm1).eventually_ge_atTop 1]
    with n hr hi htv hdeg hu ha
  let T := (bienaymeLaw μ)[|sizeEvent n]
  let a := Real.log n / -Real.log m
  let b := ⌈a + R⌉₊
  let k := attachedForestCutoff γ (2 / 3) n
  let B := finiteTreeEvent fun t => K ≤ t.size - t.maxDegreeFringe.size
  let D := finiteTreeEvent fun t => 2 * k < t.maxDegree
  let U := finiteTreeEvent fun t => t.maximalVertices.card = 1
  let P := finiteTreeEvent fun t => attachedTreePrefix t k ∈ tallSlots k 1 b
  let M := finiteTreeEvent fun t => attachedTreePrefix t.mirror k ∈ tallSlots k 1 b
  have hsub : (finiteTreeEvent fun t => a + (R + K + 1) < (t.treeHeight : ℝ)) ⊆
      B ∪ (D ∪ (Uᶜ ∪ (P ∪ M))) := by
    rintro _ ⟨t, rfl, ht⟩
    by_cases hB : K ≤ t.size - t.maxDegreeFringe.size
    · exact Or.inl ⟨t, rfl, hB⟩
    by_cases hD : 2 * k < t.maxDegree
    · exact Or.inr (Or.inl ⟨t, rfl, hD⟩)
    by_cases hU : t.maximalVertices.card = 1
    · have hb : 0 < b := by
        apply Nat.one_le_ceil_iff.mpr
        change 1 ≤ a at ha
        linarith
      have hh := height_le_outside_add_attached t
      have hhR : (t.treeHeight : ℝ) ≤ (t.size - t.maxDegreeFringe.size : ℕ) + 1 +
          t.attachedForestHeight := by exact_mod_cast hh
      have hBR : ((t.size - t.maxDegreeFringe.size : ℕ) : ℝ) < K :=
        Nat.cast_lt.mpr (lt_of_not_ge hB)
      have hb' : b ≤ t.attachedForestHeight := by
        apply Nat.ceil_le.mpr
        linarith
      exact Or.inr (Or.inr (Or.inr ((tall_attached_half t k b hb hU
        (le_of_not_gt hD) hb').imp (fun hp => ⟨t, rfl, hp⟩) (fun hm => ⟨t, rfl, hm⟩))))
    · apply Or.inr ∘ Or.inr ∘ Or.inl
      rintro ⟨s, hs, hsc⟩
      exact hU ((PlaneTree.toLocallyFinite_injective hs) ▸ hsc)
  have hp : T.real P ≤ δ + δ := by
    rw [show T.real P = (attachedTreePrefixLaw μ n k).real (tallSlots k 1 b) from
      prefix_real n k _]
    exact (measureReal_le_add_tv _ _ _ MeasurableSet.of_discrete).trans (add_le_add hi htv)
  have hmirror : T.real M = T.real P :=
    conditioned_mirror_real μ n (fun t : PlaneTree => attachedTreePrefix t k ∈ tallSlots k 1 b)
  have huc : T.real Uᶜ ≤ δ := by
    rw [measureReal_compl (measurableSet_finiteTreeEvent _)]
    exact (sub_le_sub_right measureReal_le_one _).trans hu
  calc
    _ ≤ T.real (B ∪ (D ∪ (Uᶜ ∪ (P ∪ M)))) := measureReal_mono hsub
    _ ≤ T.real B + (T.real D + (T.real Uᶜ + (T.real P + T.real M))) := by
      have hPM := measureReal_union_le (μ := T) P M
      have hUPM := (measureReal_union_le (μ := T) Uᶜ (P ∪ M)).trans (add_le_add le_rfl hPM)
      have hDUPM := (measureReal_union_le (μ := T) D (Uᶜ ∪ (P ∪ M))).trans
        (add_le_add le_rfl hUPM)
      exact (measureReal_union_le _ _).trans (add_le_add le_rfl hDUPM)
    _ ≤ ε := by
      change T.real B ≤ δ at hr
      change T.real D ≤ δ at hdeg
      dsimp [δ] at *
      linarith

lemma eventually_centered_height_small (h : IsNongenericLaw μ θ L) {γ m ε : ℝ}
    (hm : (∫ k, (k : ℝ) ∂μ) = m) (hγ : m = 1 - γ) (hγ1 : γ ≤ 1)
    (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteTreeEvent fun t => R < |(t.treeHeight : ℝ) - Real.log n / -Real.log m|) ≤ ε := by
  have hγ0 : 0 < γ := by
    have hmt := h.mean_lt_one
    rw [hm, hγ] at hmt
    linarith
  obtain ⟨R, hR, hl⟩ := eventually_height_lower h hm hγ hγ0 (show 0 < ε / 2 by positivity)
  obtain ⟨S, _, hu⟩ := eventually_height_upper h hm hγ hγ0 hγ1 (show 0 < ε / 2 by positivity)
  refine ⟨max R S, hR.trans (le_max_left _ _), ?_⟩
  filter_upwards [hl, hu] with n hln hun
  let a := Real.log n / -Real.log m
  let A := finiteTreeEvent fun t => (t.treeHeight : ℝ) < a - R
  let B := finiteTreeEvent fun t => a + S < (t.treeHeight : ℝ)
  have hsub : (finiteTreeEvent fun t => max R S < |(t.treeHeight : ℝ) - a|) ⊆ A ∪ B := by
    rintro _ ⟨t, rfl, ht⟩
    rcases lt_abs.mp ht with ht | ht
    · exact Or.inr ⟨t, rfl, by linarith [le_max_right R S]⟩
    · exact Or.inl ⟨t, rfl, by linarith [le_max_left R S]⟩
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
    change ((bienaymeLaw μ)[|sizeEvent n]).real A ≤ ε / 2 at hln
    change ((bienaymeLaw μ)[|sizeEvent n]).real B ≤ ε / 2 at hun
    linarith))

end

end BGW.LocallyFinite.NongenericHeight
