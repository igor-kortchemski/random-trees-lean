/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.Gluing

/-!
# Private geometric helpers for infinite gluing separation

This file proves the leaf and component estimates used to show that non-diagonal attachment pairs
are disjoint in a binary real tree.
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private theorem connectedComponents_mk_ne_of_mem_openSegment (h4 : FourPoint X)
    {p a b : X} (hp : p ∈ openSegment a b) :
    let a' : ↥(({p} : Set X)ᶜ) := ⟨a, by simpa using (mem_openSegment_iff.mp hp).2.1.symm⟩
    let b' : ↥(({p} : Set X)ᶜ) := ⟨b, by simpa using (mem_openSegment_iff.mp hp).2.2.symm⟩
    ConnectedComponents.mk a' ≠ ConnectedComponents.mk b' := by
  rw [mem_openSegment_iff] at hp
  dsimp only
  rw [Ne, ConnectedComponents.coe_eq_coe]
  intro heq
  have ha : a ∈ (({p} : Set X)ᶜ) := by simpa using hp.2.1.symm
  have hb : b ∈ (({p} : Set X)ᶜ) := by simpa using hp.2.2.symm
  have hbmem : b ∈ connectedComponentIn (({p} : Set X)ᶜ) a := by
    rw [connectedComponentIn_eq_image ha]
    refine ⟨⟨b, hb⟩, ?_, rfl⟩
    change connectedComponent (⟨a, ha⟩ : ↥(({p} : Set X)ᶜ)) =
      connectedComponent ⟨b, hb⟩ at heq
    rw [heq]
    exact mem_connectedComponent
  let U : Set X := {q | 0 < Metric.gromovProduct p a q}
  let V : Set X := {q | q ≠ p ∧ Metric.gromovProduct p a q = 0}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_gromovProduct p a)
  have hV : IsOpen V := isOpen_gromovProduct_eq_zero h4 p a
  have hS : connectedComponentIn (({p} : Set X)ᶜ) a ⊆ U := by
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hU hV
    · refine disjoint_left.mpr ?_
      intro q hqU hqV
      have hqU' : 0 < Metric.gromovProduct p a q := hqU
      rw [hqV.2] at hqU'
      exact lt_irrefl 0 hqU' 
    · intro q hq
      have hqp := connectedComponentIn_subset _ _ hq
      simp only [mem_compl_iff, mem_singleton_iff] at hqp
      rcases eq_or_lt_of_le (Metric.gromovProduct_nonneg p a q) with h | h
      · exact Or.inr ⟨hqp, h.symm⟩
      · exact Or.inl h
    · exact ⟨a, mem_connectedComponentIn ha, by
        simp only [U, mem_ofPred_eq, Metric.gromovProduct_self]
        exact dist_pos.mpr hp.2.1⟩
  have hbU := hS hbmem
  have hb0 := mem_segment_iff_gromovProduct_eq_zero.mp hp.1
  simp only [U, mem_ofPred_eq, hb0] at hbU
  exact lt_irrefl 0 hbU

private theorem four_le_degree_of_pairwise_openSegment (h4 : FourPoint X)
    (p : X) (f : Fin 4 → X)
    (hp : ∀ i j, i ≠ j → p ∈ openSegment (f i) (f j)) : 4 ≤ degree p := by
  let g : Fin 4 → ConnectedComponents ↥(({p} : Set X)ᶜ) := fun i ↦
    ConnectedComponents.mk ⟨f i, by
      have h := hp i 0
      simp only [mem_compl_iff, mem_singleton_iff]
      by_cases hi : i = 0
      · subst i
        exact (mem_openSegment_iff.mp (hp 0 1 (by decide))).2.1.symm
      · exact (mem_openSegment_iff.mp (hp i 0 hi)).2.1.symm⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact connectedComponents_mk_ne_of_mem_openSegment h4 (hp i j hne) hij
  have hcard := ENat.card_le_card_of_injective hg
  change (4 : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(({p} : Set X)ᶜ))
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat] using hcard

omit [MetricSpace X] in
private theorem nontrivial_of_injective_labels {x : ℕ → X} (hx : Function.Injective x) :
    Nontrivial X :=
  ⟨⟨x 0, x 1, fun h ↦ by have := hx h; omega⟩⟩

private theorem isLeaf_labels (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1) (i : ℕ) :
    IsLeaf (x i) := by
  let _ := nontrivial_of_injective_labels hx
  exact (isLeaf_iff_degree_eq_one h4 hseg (x i)).2 (hxdegree i)

private theorem sample_mem_prefix (x : ℕ → X) {i k : ℕ} (hk : k ≤ i) :
    x k ∈ span (fun j : Fin (i + 1) ↦ x j) := by
  exact sample_mem_span _ ⟨k, by omega⟩

private theorem attachment_mem_segment (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {i k : ℕ} (hk : k ≤ i) :
    attachmentPoint h4 hseg x i ∈ segment (x (i + 1)) (x k) := by
  rw [mem_segment_iff]
  exact (dist_eq_dist_spanProjection_add_dist h4 hseg _ (x (i + 1))
    (sample_mem_prefix x hk)).symm

private theorem attachment_eq_zero_or_label (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1) {i k : ℕ}
    (hp : attachmentPoint h4 hseg x i = x k)
    (hne : attachmentPoint h4 hseg x i ≠ x (i + 1)) : k = 0 := by
  by_contra hk0
  have hleaf := isLeaf_labels h4 hseg x hx hxdegree k
  have hm := attachment_mem_segment h4 hseg x (k := 0) (Nat.zero_le i)
  rw [hp] at hm
  rcases hleaf (x (i + 1)) (x 0) hm with h | h
  · exact hne (hp.trans h)
  · have heq : x k = x 0 := hp ▸ h
    exact hk0 (hx heq)

private theorem attachment_ne_sample_of_pos (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1) {i k : ℕ}
    (hi : 0 < i) (hp : attachmentPoint h4 hseg x i = x k) :
    attachmentPoint h4 hseg x i = x (i + 1) := by
  by_contra hne
  have hk0 := attachment_eq_zero_or_label h4 hseg x hx hxdegree hp hne
  subst k
  have hleaf := isLeaf_labels h4 hseg x hx hxdegree 0
  have hm := attachment_mem_segment h4 hseg x (k := 1) (Nat.succ_le_iff.mpr hi)
  rw [hp] at hm
  rcases hleaf (x (i + 1)) (x 1) hm with h | h
  · exact hne (hp.trans h)
  · have h10 : x 0 ≠ x 1 := fun h ↦ by have := hx h; omega
    exact h10 h

private theorem attachment_not_mem_prefix_of_pos (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1) {i : ℕ}
    (hi : 0 < i) (hne : attachmentPoint h4 hseg x i ≠ x (i + 1)) (k : Fin (i + 1)) :
    attachmentPoint h4 hseg x i ≠ x k := by
  intro hp
  exact hne (attachment_ne_sample_of_pos h4 hseg x hx hxdegree hi hp)

private theorem attachment_pairwise_openSegment (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {i k : ℕ}
    (hk : k ≤ i) (hne : attachmentPoint h4 hseg x i ≠ x (i + 1))
    (hp : attachmentPoint h4 hseg x i ≠ x k) :
    attachmentPoint h4 hseg x i ∈ openSegment (x (i + 1)) (x k) := by
  exact mem_openSegment_iff.mpr ⟨attachment_mem_segment h4 hseg x hk, hne, hp⟩

private theorem attachment_disjoint_of_lt (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : ∀ u : X, degree u ≤ 3) {i j : ℕ} (hij : i < j)
    (hnei : attachmentPoint h4 hseg x i ≠ x (i + 1))
    (hnej : attachmentPoint h4 hseg x j ≠ x (j + 1)) :
    attachmentPoint h4 hseg x i ≠ attachmentPoint h4 hseg x j := by
  intro hp
  have hi : 0 < i := by
    by_contra hi0
    have hi0' : i = 0 := Nat.eq_zero_of_not_pos hi0
    subst i
    rw [attachmentPoint_zero] at hnei hp
    have hx01 := attachment_ne_sample_of_pos h4 hseg x hx hxdegree (by omega : 0 < j) hp.symm
    exact hnej hx01
  let p := attachmentPoint h4 hseg x i
  have hpj : attachmentPoint h4 hseg x j = p := hp.symm
  have hpmi := spanProjection_mem h4 hseg (fun k : Fin (i + 1) ↦ x k) (x (i + 1))
  change p ∈ span (fun k : Fin (i + 1) ↦ x k) at hpmi
  simp only [span, mem_iUnion] at hpmi
  obtain ⟨a, b, hpab⟩ := hpmi
  have hpa : p ≠ x a := attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree hi hnei a
  have hpb : p ≠ x b := attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree hi hnei b
  have hpab' : p ∈ openSegment (x a) (x b) := mem_openSegment_iff.mpr ⟨hpab, hpa, hpb⟩
  have ha : (a : ℕ) ≤ i := Nat.le_of_lt_succ a.isLt
  have hb : (b : ℕ) ≤ i := Nat.le_of_lt_succ b.isLt
  have hai : (a : ℕ) ≤ j := ha.trans hij.le
  have hbi : (b : ℕ) ≤ j := hb.trans hij.le
  have hii : i + 1 ≤ j := by omega
  have hpi_a := attachment_pairwise_openSegment h4 hseg x ha hnei hpa
  have hpi_b := attachment_pairwise_openSegment h4 hseg x hb hnei hpb
  have hpja : attachmentPoint h4 hseg x j ≠ x a :=
    attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree (by omega) hnej
      ⟨a, by omega⟩
  have hpjb : attachmentPoint h4 hseg x j ≠ x b :=
    attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree (by omega) hnej
      ⟨b, by omega⟩
  have hpji : attachmentPoint h4 hseg x j ≠ x (i + 1) :=
    attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree (by omega) hnej
      ⟨i + 1, by omega⟩
  have hpj_a := attachment_pairwise_openSegment h4 hseg x hai hnej hpja
  have hpj_b := attachment_pairwise_openSegment h4 hseg x hbi hnej hpjb
  have hpj_i := attachment_pairwise_openSegment h4 hseg x hii hnej hpji
  rw [hpj] at hpj_a hpj_b hpj_i
  let f : Fin 4 → X := ![x a, x b, x (i + 1), x (j + 1)]
  have hf : ∀ r s : Fin 4, r ≠ s → p ∈ openSegment (f r) (f s) := by
    intro r s hrs
    fin_cases r <;> fin_cases s <;> simp [f] at hrs ⊢
    all_goals rw [← mem_openSegment_iff]
    · exact hpab'
    · rwa [openSegment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm]
    · rwa [openSegment_symm]
    · exact hpi_a
    · exact hpi_b
    · rwa [openSegment_symm]
    · exact hpj_a
    · exact hpj_b
    · exact hpj_i
  have h4degree := four_le_degree_of_pairwise_openSegment h4 p f hf
  have hb3 := hbinary p
  have hbad : (4 : ℕ∞) ≤ 3 := h4degree.trans hb3
  norm_num at hbad


private theorem attachment_ne_label (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1) {i k : ℕ}
    (hne : attachmentPoint h4 hseg x i ≠ x (i + 1)) (hk : 0 < k) :
    attachmentPoint h4 hseg x i ≠ x k := by
  by_cases hi : 0 < i
  · intro hp
    have hm := attachment_mem_segment h4 hseg x (k := 0) (Nat.zero_le i)
    rw [hp] at hm
    rcases isLeaf_labels h4 hseg x hx hxdegree k (x (i + 1)) (x 0) hm with h | h
    · exact hne (hp.trans h)
    · exact attachment_not_mem_prefix_of_pos h4 hseg x hx hxdegree hi hne ⟨0, by omega⟩
        (hp.trans h)
  · have hi0 : i = 0 := Nat.eq_zero_of_not_pos hi
    subst i
    rw [attachmentPoint_zero]
    intro hp
    have heq := hx hp
    omega

private theorem attachment_chain_eq (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    (hx : Function.Injective x) (hxdegree : ∀ i, degree (x i) = 1)
    (hbinary : ∀ u : X, degree u ≤ 3) {i j : ℕ} {u v w : X}
    (hnei : attachmentPoint h4 hseg x i ≠ x (i + 1))
    (hnej : attachmentPoint h4 hseg x j ≠ x (j + 1))
    (huv : (u = x (i + 1) ∧ v = attachmentPoint h4 hseg x i) ∨
      (u = attachmentPoint h4 hseg x i ∧ v = x (i + 1)))
    (hvw : (v = x (j + 1) ∧ w = attachmentPoint h4 hseg x j) ∨
      (v = attachmentPoint h4 hseg x j ∧ w = x (j + 1))) : u = w := by
  rcases huv with huv | huv <;> rcases hvw with hvw | hvw
  · exfalso
    exact attachment_ne_label h4 hseg x hx hxdegree hnei (Nat.succ_pos j)
      (huv.2.symm.trans hvw.1)
  · have hp : attachmentPoint h4 hseg x i = attachmentPoint h4 hseg x j :=
      huv.2.symm.trans hvw.1
    have hij : i = j := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact attachment_disjoint_of_lt h4 hseg x hx hxdegree hbinary h hnei hnej hp
      · exact attachment_disjoint_of_lt h4 hseg x hx hxdegree hbinary h hnej hnei hp.symm
    subst j
    exact huv.1.trans hvw.2.symm
  · have hlabel : x (i + 1) = x (j + 1) := huv.2.symm.trans hvw.1
    have hij : i = j := by have := hx hlabel; omega
    subst j
    exact huv.1.trans hvw.2.symm
  · exfalso
    exact attachment_ne_label h4 hseg x hx hxdegree hnej (Nat.succ_pos i)
      (hvw.1.symm.trans huv.2)

end BGW.ContinuumTrees.RealTree
