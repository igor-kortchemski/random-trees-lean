/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.ContinuumTrees.Gluing

/-!
# Private finite-chain helpers for infinite gluing separation

A finite chain may use each prescribed pair at most once. Removing a fixed newest pair from an
arbitrarily close chain therefore either gives a chain for the preceding prefix or two such chains,
one on each side of the removed pair. This proves zero-distance separation by induction on the
number of prescribed pairs.
-/

open Set Filter Topology Metric
open scoped ENNReal NNReal Topology

namespace BGW.ContinuumTrees.RealTree

open BGW.MetricMeasure

variable {X : Type*} [MetricSpace X]

private def PrefixPairStep (a b : ℕ → X) (i : ℕ) (u v : X) : Prop :=
  (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)

private def PrefixPair (a b : ℕ → X) (k : ℕ) (u v : X) : Prop :=
  ∃ i, i < k ∧ PrefixPairStep a b i u v

private abbrev PrefixChainStep (X : Type*) := Option ℕ × X

private def PrefixChainPath (a b : ℕ → X) (k : ℕ) :
    List (PrefixChainStep X) → X → X → Prop
  | [], u, v => u = v
  | (none, w) :: l, _u, v => PrefixChainPath a b k l w v
  | (some i, w) :: l, u, v =>
      i < k ∧ PrefixPairStep a b i u w ∧ PrefixChainPath a b k l w v

private noncomputable def PrefixChainCost : List (PrefixChainStep X) → X → ℝ
  | [], _ => 0
  | (none, w) :: l, u => dist u w + PrefixChainCost l w
  | (some _, w) :: l, _u => PrefixChainCost l w

private def PrefixChainIndices (l : List (PrefixChainStep X)) : List ℕ :=
  l.filterMap Prod.fst

private theorem prefixChainCost_nonneg (l : List (PrefixChainStep X)) (u : X) :
    0 ≤ PrefixChainCost l u := by
  induction l generalizing u with
  | nil => exact le_rfl
  | cons s l ih =>
      rcases s with ⟨_ | i, w⟩
      · exact add_nonneg dist_nonneg (ih w)
      · simpa only [PrefixChainCost] using ih w

omit [MetricSpace X] in
private theorem prefixChainPath_append {a b : ℕ → X} {k : ℕ}
    {l₁ l₂ : List (PrefixChainStep X)} {u v : X} :
    PrefixChainPath a b k (l₁ ++ l₂) u v ↔
      ∃ w, PrefixChainPath a b k l₁ u w ∧ PrefixChainPath a b k l₂ w v := by
  induction l₁ generalizing u with
  | nil =>
      constructor
      · exact fun h ↦ ⟨u, rfl, h⟩
      · rintro ⟨w, rfl, h⟩
        exact h
  | cons s l₁ ih =>
      rcases s with ⟨_ | i, z⟩
      · simpa only [List.cons_append, PrefixChainPath] using (ih (u := z))
      · simp only [List.cons_append, PrefixChainPath]
        rw [ih]
        constructor
        · rintro ⟨hi, hstep, w, hw, h⟩
          exact ⟨w, ⟨hi, hstep, hw⟩, h⟩
        · rintro ⟨w, ⟨hi, hstep, hw⟩, h⟩
          exact ⟨hi, hstep, w, hw, h⟩

private theorem prefixChainCost_append {a b : ℕ → X} {k : ℕ}
    {l₁ l₂ : List (PrefixChainStep X)} {u w : X}
    (h₁ : PrefixChainPath a b k l₁ u w) :
    PrefixChainCost (l₁ ++ l₂) u = PrefixChainCost l₁ u + PrefixChainCost l₂ w := by
  induction l₁ generalizing u with
  | nil => simp [PrefixChainPath] at h₁; subst w; simp [PrefixChainCost]
  | cons s l₁ ih =>
      rcases s with ⟨_ | i, z⟩
      · simp only [List.cons_append, PrefixChainCost]
        rw [ih h₁, add_assoc]
      · simp only [PrefixChainPath] at h₁
        simp only [PrefixChainCost]
        exact ih h₁.2.2

omit [MetricSpace X] in
private theorem prefixChainPath_prepend {a b : ℕ → X} {k : ℕ}
    {l₁ l₂ : List (PrefixChainStep X)} {u w v : X}
    (h₁ : PrefixChainPath a b k l₁ u w) (h₂ : PrefixChainPath a b k l₂ w v) :
    PrefixChainPath a b k (l₁ ++ l₂) u v :=
  prefixChainPath_append.mpr ⟨w, h₁, h₂⟩

private theorem prefixChain_duplicate {a b : ℕ → X} {k : ℕ} {u w v : X}
    {t : List (PrefixChainStep X)} {j : ℕ}
    (hfirst : j < k ∧ PrefixPairStep a b j u w)
    (ht : PrefixChainPath a b k t w v) (htnd : (PrefixChainIndices t).Nodup)
    (hj : j ∈ PrefixChainIndices t) :
    ∃ s, PrefixChainPath a b k s u v ∧ (PrefixChainIndices s).Nodup ∧
      PrefixChainCost s u ≤ PrefixChainCost t w := by
  simp only [PrefixChainIndices, List.mem_filterMap] at hj
  obtain ⟨⟨oi, z⟩, hz, hoj⟩ := hj
  cases oi with
  | none => contradiction
  | some i =>
      simp only [Option.some.injEq] at hoj
      subst i
      rw [List.mem_iff_append] at hz
      obtain ⟨pre, suf, rfl⟩ := hz
      obtain ⟨y, hpre, hlater⟩ := prefixChainPath_append.mp ht
      change j < k ∧ PrefixPairStep a b j y z ∧ PrefixChainPath a b k suf z v at hlater
      have hcost : PrefixChainCost (pre ++ (some j, z) :: suf) w =
          PrefixChainCost pre w + PrefixChainCost suf z := by
        exact prefixChainCost_append hpre
      have hndlater : (j :: PrefixChainIndices suf).Nodup := by
        apply List.Nodup.of_append_right (l₁ := PrefixChainIndices pre)
        simpa [PrefixChainIndices] using htnd
      have hnonneg := prefixChainCost_nonneg pre w
      rcases hfirst.2 with hf | hf <;> rcases hlater.2.1 with hl | hl
      · refine ⟨(some j, z) :: suf, ⟨hfirst.1, Or.inl ⟨hf.1, hl.2⟩, hlater.2.2⟩,
          hndlater, ?_⟩
        simp only [PrefixChainCost]
        rw [hcost]
        linarith
      · have huy : u = z := hf.1.trans hl.2.symm
        subst u
        refine ⟨suf, hlater.2.2, hndlater.tail, ?_⟩
        rw [hcost]
        linarith
      · have huy : u = z := hf.1.trans hl.2.symm
        subst u
        refine ⟨suf, hlater.2.2, hndlater.tail, ?_⟩
        rw [hcost]
        linarith
      · refine ⟨(some j, z) :: suf, ⟨hfirst.1, Or.inr ⟨hf.1, hl.2⟩, hlater.2.2⟩,
          hndlater, ?_⟩
        simp only [PrefixChainCost]
        rw [hcost]
        linarith

private theorem exists_nodup_prefixChain {a b : ℕ → X} {k : ℕ}
    {l : List (PrefixChainStep X)} {u v : X} (h : PrefixChainPath a b k l u v) :
    ∃ t, PrefixChainPath a b k t u v ∧ (PrefixChainIndices t).Nodup ∧
      PrefixChainCost t u ≤ PrefixChainCost l u := by
  induction l generalizing u with
  | nil => exact ⟨[], h, by simp [PrefixChainIndices], le_rfl⟩
  | cons s l ih =>
      rcases s with ⟨_ | j, w⟩
      · obtain ⟨t, ht, htnd, hcost⟩ := ih h
        refine ⟨(none, w) :: t, ht, htnd, ?_⟩
        simp only [PrefixChainCost]
        exact add_le_add_right hcost _
      · obtain ⟨t, ht, htnd, hcost⟩ := ih h.2.2
        by_cases hj : j ∈ PrefixChainIndices t
        · obtain ⟨s, hs, hsnd, hscost⟩ := prefixChain_duplicate ⟨h.1, h.2.1⟩ ht htnd hj
          exact ⟨s, hs, hsnd, hscost.trans hcost⟩
        · refine ⟨(some j, w) :: t, ⟨h.1, h.2.1, ht⟩, ?_, hcost⟩
          change (j :: PrefixChainIndices t).Nodup
          exact List.nodup_cons.mpr ⟨hj, htnd⟩


omit [MetricSpace X] in
private theorem prefixChainPath_lower {a b : ℕ → X} {k : ℕ}
    {l : List (PrefixChainStep X)} {u v : X}
    (h : PrefixChainPath a b (k + 1) l u v) (hk : k ∉ PrefixChainIndices l) :
    PrefixChainPath a b k l u v := by
  induction l generalizing u with
  | nil => exact h
  | cons s l ih =>
      rcases s with ⟨_ | i, w⟩
      · exact ih h hk
      · change i < k + 1 ∧ PrefixPairStep a b i u w ∧
          PrefixChainPath a b (k + 1) l w v at h
        change k ∉ i :: PrefixChainIndices l at hk
        have hik : i ≠ k := by
          intro hik
          exact hk (by simp [hik])
        have htail : k ∉ PrefixChainIndices l := by
          intro hmem
          exact hk (by simp [hmem])
        exact ⟨by omega, h.2.1, ih h.2.2 htail⟩

omit [MetricSpace X] in
private theorem prefixChainPath_mono {a b : ℕ → X} {k k' : ℕ}
    {l : List (PrefixChainStep X)} {u v : X} (hkk : k ≤ k')
    (h : PrefixChainPath a b k l u v) : PrefixChainPath a b k' l u v := by
  induction l generalizing u with
  | nil => exact h
  | cons s l ih =>
      rcases s with ⟨_ | i, w⟩
      · exact ih h
      · exact ⟨lt_of_lt_of_le h.1 hkk, h.2.1, ih h.2.2⟩

omit [MetricSpace X] in
private theorem prefixChain_split_last {a b : ℕ → X} {k : ℕ}
    {l : List (PrefixChainStep X)} {u v : X}
    (h : PrefixChainPath a b (k + 1) l u v) (hnd : (PrefixChainIndices l).Nodup)
    (hk : k ∈ PrefixChainIndices l) :
    ∃ pre y z suf, l = pre ++ (some k, z) :: suf ∧
      PrefixChainPath a b k pre u y ∧ PrefixPairStep a b k y z ∧
      PrefixChainPath a b k suf z v := by
  simp only [PrefixChainIndices, List.mem_filterMap] at hk
  obtain ⟨⟨oi, z⟩, hz, hok⟩ := hk
  cases oi with
  | none => contradiction
  | some i =>
      simp only [Option.some.injEq] at hok
      subst i
      rw [List.mem_iff_append] at hz
      obtain ⟨pre, suf, rfl⟩ := hz
      obtain ⟨y, hpre, hlater⟩ := prefixChainPath_append.mp h
      change k < k + 1 ∧ PrefixPairStep a b k y z ∧
        PrefixChainPath a b (k + 1) suf z v at hlater
      have hnd' : (PrefixChainIndices pre ++ k :: PrefixChainIndices suf).Nodup := by
        simpa [PrefixChainIndices] using hnd
      have hkpre : k ∉ PrefixChainIndices pre := by
        intro hmem
        have hd := (List.nodup_append'.mp hnd').2.2
        exact (List.disjoint_left.mp hd hmem) (by simp)
      have hksuf : k ∉ PrefixChainIndices suf :=
        (List.nodup_cons.mp (List.Nodup.of_append_right hnd')).1
      exact ⟨pre, y, z, suf, rfl, prefixChainPath_lower hpre hkpre, hlater.2.1,
        prefixChainPath_lower hlater.2.2 hksuf⟩

private theorem exists_prefixChain_of_list (a b : ℕ → X) (k : ℕ) (u v : X) (l : List X) :
    ∃ s, PrefixChainPath a b k s u v ∧ PrefixChainCost s u =
      (((u :: l).zipWith
        (IdentificationQuotient.preNNDist
          (fun i : GluIndex (k + 1 : ℕ∞) ↦ a i.1) (fun i ↦ b i.1))
        (l ++ [v])).sum : ℝ) := by
  induction l generalizing u with
  | nil =>
      by_cases h : IdentificationQuotient.IsPrescribedPair
          (fun i : GluIndex (k + 1 : ℕ∞) ↦ a i.1) (fun i ↦ b i.1) u v
      · obtain ⟨i, hi⟩ := h
        have hp : IdentificationQuotient.IsPrescribedPair
            (fun i : GluIndex (k + 1 : ℕ∞) ↦ a i.1) (fun i ↦ b i.1) u v := ⟨i, hi⟩
        have hik' : i.1 + 1 < k + 1 := by exact_mod_cast i.2
        have hik : i.1 < k := by omega
        refine ⟨[(some i.1, v)], ⟨hik, hi, rfl⟩, ?_⟩
        simp [PrefixChainCost, IdentificationQuotient.preNNDist, hp]
      · refine ⟨[(none, v)], rfl, ?_⟩
        simp [PrefixChainCost, IdentificationQuotient.preNNDist, h]
  | cons w l ih =>
      obtain ⟨s, hs, hcost⟩ := ih w
      by_cases h : IdentificationQuotient.IsPrescribedPair
          (fun i : GluIndex (k + 1 : ℕ∞) ↦ a i.1) (fun i ↦ b i.1) u w
      · obtain ⟨i, hi⟩ := h
        have hp : IdentificationQuotient.IsPrescribedPair
            (fun i : GluIndex (k + 1 : ℕ∞) ↦ a i.1) (fun i ↦ b i.1) u w := ⟨i, hi⟩
        have hik' : i.1 + 1 < k + 1 := by exact_mod_cast i.2
        have hik : i.1 < k := by omega
        refine ⟨(some i.1, w) :: s, ⟨hik, hi, hs⟩, ?_⟩
        simp only [PrefixChainCost]
        rw [hcost]
        simp [IdentificationQuotient.preNNDist, hp]
      · refine ⟨(none, w) :: s, hs, ?_⟩
        simp only [PrefixChainCost]
        rw [hcost]
        simp [IdentificationQuotient.preNNDist, h]

private theorem exists_nodup_prefixChain_of_eps (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) {u v : X}
    (hzero : dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
      (gluProj h4 hseg x (k + 1 : ℕ∞) v) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l, PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i) k l u v ∧
      (PrefixChainIndices l).Nodup ∧ PrefixChainCost l u < ε := by
  have hcoe : (IdentificationQuotient.chainNNDist (gluLeft x (k + 1 : ℕ∞))
      (gluRight h4 hseg x (k + 1 : ℕ∞)) u v : ℝ) = 0 := by
    rw [← IdentificationQuotient.dist_proj]
    exact hzero
  have hnn : IdentificationQuotient.chainNNDist (gluLeft x (k + 1 : ℕ∞))
      (gluRight h4 hseg x (k + 1 : ℕ∞)) u v = 0 := by
    exact_mod_cast hcoe
  have hi : (⨅ l : List X, ((u :: l).zipWith
      (IdentificationQuotient.preNNDist (gluLeft x (k + 1 : ℕ∞))
        (gluRight h4 hseg x (k + 1 : ℕ∞))) (l ++ [v])).sum) < (⟨ε, hε.le⟩ : ℝ≥0) := by
    change IdentificationQuotient.chainNNDist (gluLeft x (k + 1 : ℕ∞))
      (gluRight h4 hseg x (k + 1 : ℕ∞)) u v < _
    rw [hnn]
    exact_mod_cast hε
  obtain ⟨l, hl⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp hi
  obtain ⟨s, hs, hscost⟩ := exists_prefixChain_of_list
    (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i) k u v l
  change PrefixChainCost s u = (((u :: l).zipWith
    (IdentificationQuotient.preNNDist (gluLeft x (k + 1 : ℕ∞))
      (gluRight h4 hseg x (k + 1 : ℕ∞))) (l ++ [v])).sum : ℝ) at hscost
  obtain ⟨t, ht, htnd, htcost⟩ := exists_nodup_prefixChain hs
  refine ⟨t, ht, htnd, htcost.trans_lt ?_⟩
  rw [hscost]
  exact (NNReal.coe_lt_coe).2 hl

private theorem dist_gluProj_le_prefixChainCost (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ)
    {l : List (PrefixChainStep X)} {u v : X}
    (h : PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i) k l u v) :
    dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) v) ≤
      PrefixChainCost l u := by
  induction l generalizing u with
  | nil => change u = v at h; subst v; simp [PrefixChainCost]
  | cons s l ih =>
      rcases s with ⟨_ | i, w⟩
      · calc
          dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) v) ≤
              dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) w) +
                dist (gluProj h4 hseg x (k + 1 : ℕ∞) w)
                  (gluProj h4 hseg x (k + 1 : ℕ∞) v) := dist_triangle _ _ _
          _ ≤ dist u w + PrefixChainCost l w :=
            add_le_add (IdentificationQuotient.dist_proj_le _ _ _ _) (ih h)
      · have hzero : dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
            (gluProj h4 hseg x (k + 1 : ℕ∞) w) = 0 := by
          let j : GluIndex (k + 1 : ℕ∞) := ⟨i, by exact_mod_cast Nat.succ_lt_succ h.1⟩
          rcases h.2.1 with hp | hp
          · rw [hp.1, hp.2]
            exact (congrArg (fun z ↦ dist z
              (gluProj h4 hseg x (k + 1 : ℕ∞) (attachmentPoint h4 hseg x i)))
              (gluProj_label_eq h4 hseg x j)).trans (dist_self _)
          · rw [hp.1, hp.2, dist_comm]
            exact (congrArg (fun z ↦ dist z
              (gluProj h4 hseg x (k + 1 : ℕ∞) (attachmentPoint h4 hseg x i)))
              (gluProj_label_eq h4 hseg x j)).trans (dist_self _)
        calc
          dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) v) ≤
              dist (gluProj h4 hseg x (k + 1 : ℕ∞) u) (gluProj h4 hseg x (k + 1 : ℕ∞) w) +
                dist (gluProj h4 hseg x (k + 1 : ℕ∞) w)
                  (gluProj h4 hseg x (k + 1 : ℕ∞) v) := dist_triangle _ _ _
          _ = dist (gluProj h4 hseg x (k + 1 : ℕ∞) w)
              (gluProj h4 hseg x (k + 1 : ℕ∞) v) := by rw [hzero, zero_add]
          _ ≤ PrefixChainCost l w := ih h.2.2

private theorem dist_le_prefixChainCost_zero (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X)
    {l : List (PrefixChainStep X)} {u v : X}
    (h : PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i) 0 l u v) :
    dist u v ≤ PrefixChainCost l u := by
  induction l generalizing u with
  | nil => change u = v at h; subst v; simp [PrefixChainCost]
  | cons s l ih =>
      rcases s with ⟨_ | i, w⟩
      · exact (dist_triangle _ _ _).trans (add_le_add_right (ih h) _)
      · exact (Nat.not_lt_zero i h.1).elim

private theorem eqvGen_prefix_of_dist_zero (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) {u v : X}
    (hzero : dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
      (gluProj h4 hseg x (k + 1 : ℕ∞) v) = 0) :
    Relation.EqvGen (PrefixPair (fun i ↦ x (i + 1))
      (fun i ↦ attachmentPoint h4 hseg x i) k) u v := by
  induction k generalizing u v with
  | zero =>
      have hdist : dist u v = 0 := by
        apply le_antisymm _ dist_nonneg
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨l, hl, _, hlcost⟩ := exists_nodup_prefixChain_of_eps h4 hseg x 0 hzero hε
        exact (dist_le_prefixChainCost_zero h4 hseg x hl).trans (by linarith)
      exact dist_eq_zero.mp hdist ▸ Relation.EqvGen.refl u
  | succ k ih =>
      have hcases (ε : ℝ) (hε : 0 < ε) :
          (∃ l, PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i)
              k l u v ∧ PrefixChainCost l u < ε) ∨
          ∃ y z, PrefixPairStep (fun i ↦ x (i + 1))
            (fun i ↦ attachmentPoint h4 hseg x i) k y z ∧
            (∃ l, PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i)
              k l u y ∧ PrefixChainCost l u < ε) ∧
            (∃ l, PrefixChainPath (fun i ↦ x (i + 1)) (fun i ↦ attachmentPoint h4 hseg x i)
              k l z v ∧ PrefixChainCost l z < ε) := by
        obtain ⟨l, hl, hnd, hlcost⟩ :=
          exists_nodup_prefixChain_of_eps h4 hseg x (k + 1) hzero hε
        by_cases hk : k ∈ PrefixChainIndices l
        · obtain ⟨pre, y, z, suf, rfl, hpre, hp, hsuf⟩ := prefixChain_split_last hl hnd hk
          have hcost : PrefixChainCost (pre ++ (some k, z) :: suf) u =
              PrefixChainCost pre u + PrefixChainCost suf z := by
            exact prefixChainCost_append (prefixChainPath_mono (Nat.le_succ k) hpre)
          right
          refine ⟨y, z, hp, ⟨pre, hpre, ?_⟩, ⟨suf, hsuf, ?_⟩⟩
          · have hnonneg := prefixChainCost_nonneg suf z
            rw [hcost] at hlcost
            linarith
          · have hnonneg := prefixChainCost_nonneg pre u
            rw [hcost] at hlcost
            linarith
        · exact Or.inl ⟨l, prefixChainPath_lower hl hk, hlcost⟩
      let d₁ := dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
        (gluProj h4 hseg x (k + 1 : ℕ∞) v)
      let d₂ := dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
          (gluProj h4 hseg x (k + 1 : ℕ∞) (x (k + 1))) +
        dist (gluProj h4 hseg x (k + 1 : ℕ∞) (attachmentPoint h4 hseg x k))
          (gluProj h4 hseg x (k + 1 : ℕ∞) v)
      let d₃ := dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
          (gluProj h4 hseg x (k + 1 : ℕ∞) (attachmentPoint h4 hseg x k)) +
        dist (gluProj h4 hseg x (k + 1 : ℕ∞) (x (k + 1)))
          (gluProj h4 hseg x (k + 1 : ℕ∞) v)
      have hsum {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + s = 0) : r = 0 ∧ s = 0 := by
        constructor <;> linarith
      have hroute : d₁ = 0 ∨ d₂ = 0 ∨ d₃ = 0 := by
        by_contra h
        push Not at h
        have hd₁ : 0 < d₁ := lt_of_le_of_ne dist_nonneg (Ne.symm h.1)
        have hd₂ : 0 < d₂ := lt_of_le_of_ne (add_nonneg dist_nonneg dist_nonneg)
          (Ne.symm h.2.1)
        have hd₃ : 0 < d₃ := lt_of_le_of_ne (add_nonneg dist_nonneg dist_nonneg)
          (Ne.symm h.2.2)
        let ε := min d₁ (min d₂ d₃) / 3
        have hε : 0 < ε := by positivity
        have hε₁ : ε < d₁ := by dsimp only [ε]; linarith [min_le_left d₁ (min d₂ d₃)]
        have hε₂ : 2 * ε < d₂ := by
          dsimp only [ε]
          linarith [min_le_right d₁ (min d₂ d₃), min_le_left d₂ d₃]
        have hε₃ : 2 * ε < d₃ := by
          dsimp only [ε]
          linarith [min_le_right d₁ (min d₂ d₃), min_le_right d₂ d₃]
        rcases hcases ε hε with ⟨l, hl, hlcost⟩ | ⟨y, z, hp, hu', hv'⟩
        · have hdle := dist_gluProj_le_prefixChainCost h4 hseg x k hl
          dsimp only [d₁] at hd₁ hε₁
          linarith
        · rcases hp with hp | hp
          · obtain ⟨lu, hlu, hucost⟩ := hu'
            obtain ⟨lv, hlv, hvcost⟩ := hv'
            have hule := dist_gluProj_le_prefixChainCost h4 hseg x k hlu
            have hvle := dist_gluProj_le_prefixChainCost h4 hseg x k hlv
            rcases hp with ⟨rfl, rfl⟩
            dsimp only [d₂] at hd₂ hε₂
            linarith
          · obtain ⟨lu, hlu, hucost⟩ := hu'
            obtain ⟨lv, hlv, hvcost⟩ := hv'
            have hule := dist_gluProj_le_prefixChainCost h4 hseg x k hlu
            have hvle := dist_gluProj_le_prefixChainCost h4 hseg x k hlv
            rcases hp with ⟨rfl, rfl⟩
            dsimp only [d₃] at hd₃ hε₃
            linarith
      have hlift {u v : X} (h : Relation.EqvGen (PrefixPair (fun i ↦ x (i + 1))
          (fun i ↦ attachmentPoint h4 hseg x i) k) u v) :
          Relation.EqvGen (PrefixPair (fun i ↦ x (i + 1))
            (fun i ↦ attachmentPoint h4 hseg x i) (k + 1)) u v := by
        induction h with
        | rel u v h =>
            obtain ⟨i, hi, hp⟩ := h
            exact Relation.EqvGen.rel _ _ ⟨i, by omega, hp⟩
        | refl u => exact Relation.EqvGen.refl u
        | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans u v w _ _ huv hvw => exact Relation.EqvGen.trans _ _ _ huv hvw
      rcases hroute with hd | hd | hd
      · exact hlift (ih hd)
      · obtain ⟨hu, hv⟩ := hsum dist_nonneg dist_nonneg hd
        exact Relation.EqvGen.trans _ _ _ (hlift (ih hu))
          (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ ⟨k, Nat.lt_succ_self k, Or.inl ⟨rfl, rfl⟩⟩)
            (hlift (ih hv)))
      · obtain ⟨hu, hv⟩ := hsum dist_nonneg dist_nonneg hd
        exact Relation.EqvGen.trans _ _ _ (hlift (ih hu))
          (Relation.EqvGen.trans _ _ _
            (Relation.EqvGen.rel _ _ ⟨k, Nat.lt_succ_self k, Or.inr ⟨rfl, rfl⟩⟩)
            (hlift (ih hv)))

private theorem eqvGen_prefixPair_top (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) {k : ℕ} {u v : X}
    (h : Relation.EqvGen (PrefixPair (fun i ↦ x (i + 1))
      (fun i ↦ attachmentPoint h4 hseg x i) k) u v) :
    Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
      (gluRight h4 hseg x (⊤ : ℕ∞))) u v := by
  induction h with
  | rel u v h =>
      obtain ⟨i, _, hi⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨⟨i, by simp⟩, hi⟩
  | refl u => exact Relation.EqvGen.refl u
  | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans u v w _ _ huv hvw => exact Relation.EqvGen.trans _ _ _ huv hvw

private theorem eqvGen_of_dist_gluProj_prefix_zero (h4 : FourPoint X)
    (hseg : ∀ a b : X, ∃ γ, IsSegment a b γ) (x : ℕ → X) (k : ℕ) {u v : X}
    (h : dist (gluProj h4 hseg x (k + 1 : ℕ∞) u)
      (gluProj h4 hseg x (k + 1 : ℕ∞) v) = 0) :
    Relation.EqvGen (IdentificationQuotient.IsPrescribedPair (gluLeft x (⊤ : ℕ∞))
      (gluRight h4 hseg x (⊤ : ℕ∞))) u v :=
  eqvGen_prefixPair_top h4 hseg x (eqvGen_prefix_of_dist_zero h4 hseg x k h)

end BGW.ContinuumTrees.RealTree
