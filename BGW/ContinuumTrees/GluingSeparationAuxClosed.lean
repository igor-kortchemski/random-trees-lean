/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.GluingSeparationAux

/-!
# Private compactness helpers for infinite gluing separation

Long attachment sticks yield uniformly separated midpoints. Compactness consequently makes their
lengths tend to zero and gives sequential closedness of the diagonal-or-one-pair relation.
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private noncomputable def attachmentMidpoint (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) : X :=
  Classical.choose (hseg (x (i + 1)) (attachmentPoint h4 hseg x i))
    (dist (x (i + 1)) (attachmentPoint h4 hseg x i) / 2)

private theorem attachmentMidpoint_mem_segment (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    attachmentMidpoint h4 hseg x i ∈ segment (x (i + 1)) (attachmentPoint h4 hseg x i) := by
  let γ := Classical.choose (hseg (x (i + 1)) (attachmentPoint h4 hseg x i))
  have hγ : IsSegment (x (i + 1)) (attachmentPoint h4 hseg x i) γ := Classical.choose_spec _
  rw [segment_eq_image h4 hγ]
  refine ⟨dist (x (i + 1)) (attachmentPoint h4 hseg x i) / 2, ?_, rfl⟩
  have hnonneg : 0 ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i) := dist_nonneg
  exact ⟨by positivity, by linarith⟩

private theorem attachmentMidpoint_dist_left (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    dist (x (i + 1)) (attachmentMidpoint h4 hseg x i) =
      dist (x (i + 1)) (attachmentPoint h4 hseg x i) / 2 := by
  let γ := Classical.choose (hseg (x (i + 1)) (attachmentPoint h4 hseg x i))
  have hγ : IsSegment (x (i + 1)) (attachmentPoint h4 hseg x i) γ := Classical.choose_spec _
  apply hγ.dist_left
  have hnonneg : 0 ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i) := dist_nonneg
  exact ⟨by positivity, by linarith⟩

private theorem attachmentMidpoint_dist_right (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (i : ℕ) :
    dist (attachmentMidpoint h4 hseg x i) (attachmentPoint h4 hseg x i) =
      dist (x (i + 1)) (attachmentPoint h4 hseg x i) / 2 := by
  let γ := Classical.choose (hseg (x (i + 1)) (attachmentPoint h4 hseg x i))
  have hγ : IsSegment (x (i + 1)) (attachmentPoint h4 hseg x i) γ := Classical.choose_spec _
  have hnonneg : 0 ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i) := dist_nonneg
  change dist (γ (dist (x (i + 1)) (attachmentPoint h4 hseg x i) / 2))
    (attachmentPoint h4 hseg x i) = _
  rw [hγ.dist_right ⟨by positivity, by linarith⟩]
  ring

private theorem span_mono_prefix (x : ℕ → X) {i j : ℕ} (hij : i ≤ j) :
    span (fun k : Fin (i + 1) ↦ x k) ⊆ span (fun k : Fin (j + 1) ↦ x k) := by
  intro z hz
  simp only [span, mem_iUnion] at hz ⊢
  obtain ⟨a, b, hz⟩ := hz
  exact ⟨Fin.castLE (Nat.add_le_add_right hij 1) a,
    Fin.castLE (Nat.add_le_add_right hij 1) b, hz⟩

private theorem attachment_mem_prefix_later (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {i j : ℕ} (hij : i ≤ j) :
    attachmentPoint h4 hseg x i ∈ span (fun k : Fin (j + 1) ↦ x k) := by
  exact span_mono_prefix x hij (spanProjection_mem h4 hseg _ (x (i + 1)))

private theorem midpoint_mem_prefix_of_lt (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {i j : ℕ} (hij : i < j) :
    attachmentMidpoint h4 hseg x i ∈ span (fun k : Fin (j + 1) ↦ x k) := by
  apply segment_subset_span h4 hseg _ (sample_mem_prefix x (by omega : i + 1 ≤ j))
    (attachment_mem_prefix_later h4 hseg x hij.le)
  exact attachmentMidpoint_mem_segment h4 hseg x i

private theorem half_attachment_dist_le_midpoint_dist (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {i j : ℕ} (hij : i < j) :
    dist (x (j + 1)) (attachmentPoint h4 hseg x j) / 2 ≤
      dist (attachmentMidpoint h4 hseg x i) (attachmentMidpoint h4 hseg x j) := by
  have hproj := dist_eq_dist_spanProjection_add_dist h4 hseg
    (fun k : Fin (j + 1) ↦ x k) (x (j + 1)) (midpoint_mem_prefix_of_lt h4 hseg x hij)
  have htri := dist_triangle (x (j + 1)) (attachmentMidpoint h4 hseg x j)
    (attachmentMidpoint h4 hseg x i)
  rw [attachmentMidpoint_dist_left h4 hseg x j] at htri
  change dist (x (j + 1)) (attachmentMidpoint h4 hseg x i) =
    dist (x (j + 1)) (attachmentPoint h4 hseg x j) +
      dist (attachmentPoint h4 hseg x j) (attachmentMidpoint h4 hseg x i) at hproj
  rw [dist_comm (attachmentMidpoint h4 hseg x j) (attachmentMidpoint h4 hseg x i)] at htri
  linarith [dist_nonneg (x := attachmentPoint h4 hseg x j)
    (y := attachmentMidpoint h4 hseg x i)]

private theorem finite_long_attachments [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {ε : ℝ} (hε : 0 < ε) :
    {i : ℕ | ε ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i)}.Finite := by
  classical
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact (s := (univ : Set X))
    isCompact_univ (show 0 < ε / 4 by positivity)
  let S := {i : ℕ | ε ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i)}
  have hmem (i : S) : ∃ q ∈ t, dist (attachmentMidpoint h4 hseg x i.1) q < ε / 4 := by
    have hm := hcover (mem_univ (attachmentMidpoint h4 hseg x i.1))
    simp only [mem_iUnion, mem_ball] at hm
    obtain ⟨q, hqt, hq⟩ := hm
    exact ⟨q, hqt, hq⟩
  choose q hqt hq using hmem
  have hqinj : Function.Injective q := by
    intro i j hij
    apply Subtype.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have hsep := half_attachment_dist_le_midpoint_dist h4 hseg x hlt
      have hi := hq i
      have hj := hq j
      rw [hij] at hi
      have hεj : ε ≤ dist (x (j.1 + 1)) (attachmentPoint h4 hseg x j.1) := j.2
      have htri := dist_triangle (attachmentMidpoint h4 hseg x i.1) (q j)
        (attachmentMidpoint h4 hseg x j.1)
      rw [dist_comm (q j) (attachmentMidpoint h4 hseg x j.1)] at htri
      linarith
    · have hsep := half_attachment_dist_le_midpoint_dist h4 hseg x hlt
      have hi := hq i
      have hj := hq j
      rw [← hij] at hj
      rw [dist_comm] at hsep
      rw [dist_comm (attachmentPoint h4 hseg x i.1) (x (i.1 + 1))] at hsep
      have hεi : ε ≤ dist (x (i.1 + 1)) (attachmentPoint h4 hseg x i.1) := i.2
      have htri := dist_triangle (attachmentMidpoint h4 hseg x j.1) (q i)
        (attachmentMidpoint h4 hseg x i.1)
      rw [dist_comm (q i) (attachmentMidpoint h4 hseg x i.1)] at htri
      linarith
  let _ : Finite t := finite_coe_iff.mpr ht
  let q' : S → t := fun i ↦ ⟨q i, hqt i⟩
  have hfin : Finite S := Finite.of_injective q' fun i j hij ↦
    hqinj (congrArg Subtype.val hij)
  exact finite_coe_iff.mpr hfin

private theorem tendsto_attachment_dist [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    Tendsto (fun i ↦ dist (x (i + 1)) (attachmentPoint h4 hseg x i)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S := {i : ℕ | ε ≤ dist (x (i + 1)) (attachmentPoint h4 hseg x i)}
  have hS : S.Finite := finite_long_attachments h4 hseg x hε
  refine ⟨hS.toFinset.sup id + 1, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  by_contra hnot
  have hnS : n ∈ S := by exact le_of_not_gt hnot
  have hnle : n ≤ hS.toFinset.sup id := Finset.le_sup (f := id) (hS.mem_toFinset.mpr hnS)
  omega


private theorem isClosed_explicit_attachment_relation [CompactSpace X] (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) :
    IsClosed {w : X × X | w.1 = w.2 ∨ ∃ i : GluIndex (⊤ : ℕ∞),
      (w.1 = x (i.1 + 1) ∧ w.2 = attachmentPoint h4 hseg x i.1) ∨
        (w.1 = attachmentPoint h4 hseg x i.1 ∧ w.2 = x (i.1 + 1))} := by
  apply IsSeqClosed.isClosed
  intro w z hw hlim
  classical
  by_cases hdiag : ∃ᶠ n in atTop, (w n).1 = (w n).2
  · obtain ⟨φ, hφ, hφdiag⟩ := extraction_of_frequently_atTop hdiag
    have hlimφ := hlim.comp hφ.tendsto_atTop
    have hfirst := (continuous_fst.tendsto z).comp hlimφ
    have hsecond := (continuous_snd.tendsto z).comp hlimφ
    change Tendsto (fun n ↦ (w (φ n)).1) atTop (𝓝 z.1) at hfirst
    change Tendsto (fun n ↦ (w (φ n)).2) atTop (𝓝 z.2) at hsecond
    have hfirst' : Tendsto (fun n ↦ (w (φ n)).1) atTop (𝓝 z.2) := by
      simpa only [Function.comp_apply, hφdiag] using hsecond
    exact Or.inl (tendsto_nhds_unique hfirst hfirst')
  · simp only [Filter.Frequently, not_not] at hdiag
    obtain ⟨φ, hφ, hnd⟩ := extraction_of_eventually_atTop hdiag
    let w' : ℕ → X × X := fun n ↦ w (φ n)
    have hlim' := hlim.comp hφ.tendsto_atTop
    have hw' (n : ℕ) := hw (φ n)
    have hp (n : ℕ) : ∃ i : GluIndex (⊤ : ℕ∞),
        ((w' n).1 = x (i.1 + 1) ∧ (w' n).2 = attachmentPoint h4 hseg x i.1) ∨
          ((w' n).1 = attachmentPoint h4 hseg x i.1 ∧ (w' n).2 = x (i.1 + 1)) :=
      (hw' n).resolve_left (hnd n)
    choose idx hidx using hp
    by_cases hfixed : ∃ i, ∃ᶠ n in atTop, idx n = i
    · obtain ⟨i, hi⟩ := hfixed
      obtain ⟨φ, hφ, hφidx⟩ := extraction_of_frequently_atTop hi
      by_cases hforward : ∃ᶠ n in atTop, (w' (φ n)).1 = x (i.1 + 1)
      · obtain ⟨ψ, hψ, hψforward⟩ := extraction_of_frequently_atTop hforward
        have hρ : StrictMono (φ ∘ ψ) := hφ.comp hψ
        have hlimρ := hlim'.comp hρ.tendsto_atTop
        have hfirst := (continuous_fst.tendsto z).comp hlimρ
        have hsecond := (continuous_snd.tendsto z).comp hlimρ
        have hpair (n : ℕ) : (w' (φ (ψ n))).1 = x (i.1 + 1) ∧
            (w' (φ (ψ n))).2 = attachmentPoint h4 hseg x i.1 := by
          have hp := hidx (φ (ψ n))
          rw [hφidx (ψ n)] at hp
          rcases hp with hp | hp
          · exact hp
          · exfalso
            exact hnd (φ (ψ n)) ((hψforward n).trans hp.2.symm)
        have hfirstconst : Tendsto (fun n ↦ (w' (φ (ψ n))).1) atTop
            (𝓝 (x (i.1 + 1))) := by simp only [hpair, tendsto_const_nhds]
        have hsecondconst : Tendsto (fun n ↦ (w' (φ (ψ n))).2) atTop
            (𝓝 (attachmentPoint h4 hseg x i.1)) := by simp only [hpair, tendsto_const_nhds]
        exact Or.inr ⟨i, Or.inl ⟨tendsto_nhds_unique hfirst hfirstconst,
          tendsto_nhds_unique hsecond hsecondconst⟩⟩
      · simp only [Filter.Frequently, not_not] at hforward
        obtain ⟨ψ, hψ, hψforward⟩ := extraction_of_eventually_atTop hforward
        have hρ : StrictMono (φ ∘ ψ) := hφ.comp hψ
        have hlimρ := hlim'.comp hρ.tendsto_atTop
        have hfirst := (continuous_fst.tendsto z).comp hlimρ
        have hsecond := (continuous_snd.tendsto z).comp hlimρ
        have hpair (n : ℕ) : (w' (φ (ψ n))).1 = attachmentPoint h4 hseg x i.1 ∧
            (w' (φ (ψ n))).2 = x (i.1 + 1) := by
          have hp := hidx (φ (ψ n))
          rw [hφidx (ψ n)] at hp
          rcases hp with hp | hp
          · exact (hψforward n hp.1).elim
          · exact hp
        have hfirstconst : Tendsto (fun n ↦ (w' (φ (ψ n))).1) atTop
            (𝓝 (attachmentPoint h4 hseg x i.1)) := by simp only [hpair, tendsto_const_nhds]
        have hsecondconst : Tendsto (fun n ↦ (w' (φ (ψ n))).2) atTop
            (𝓝 (x (i.1 + 1))) := by simp only [hpair, tendsto_const_nhds]
        exact Or.inr ⟨i, Or.inr ⟨tendsto_nhds_unique hfirst hfirstconst,
          tendsto_nhds_unique hsecond hsecondconst⟩⟩
    · simp only [not_exists, Filter.Frequently, not_not] at hfixed
      have hidxtop : Tendsto (fun n ↦ (idx n).1) atTop atTop := by
        refine tendsto_atTop.2 fun N ↦ ?_
        have he : ∀ᶠ n in atTop, ∀ k ∈ Finset.range N, (idx n).1 ≠ k :=
          (Finset.eventually_all (Finset.range N)).2 fun k _ ↦
            (hfixed ⟨k, by simp⟩).mono fun n hne hval ↦ hne (Subtype.ext hval)
        filter_upwards [he] with n hn
        by_contra hnot
        exact hn (idx n).1 (Finset.mem_range.mpr (Nat.lt_of_not_ge hnot)) rfl
      have hlength := (tendsto_attachment_dist h4 hseg x).comp hidxtop
      have hdistzero : Tendsto (fun n ↦ dist ((w' n).1) ((w' n).2)) atTop (𝓝 0) := by
        apply hlength.congr'
        filter_upwards [] with n
        rcases hidx n with hp | hp
        · rw [hp.1, hp.2]
          rfl
        · rw [hp.1, hp.2, dist_comm]
          rfl
      have hdistlim := (continuous_dist.tendsto z).comp hlim'
      have hzero : dist z.1 z.2 = 0 := tendsto_nhds_unique hdistlim hdistzero
      exact Or.inl (dist_eq_zero.mp hzero)

end BGW.ContinuumTrees.RealTree
