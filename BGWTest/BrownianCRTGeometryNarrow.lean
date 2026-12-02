/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BrownianCRTGeometry

/-!
# Narrow deterministic consumers of Brownian CRT geometry

The tent fixture shows why two-sided-below is needed, and the branch-point fixture checks the
sharp degree-three bound. All test declarations are private to this consumer.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open BGW.ContinuumTrees.RealTree

namespace BGW.ContinuumTrees.Coding

private theorem components_mk_ne_of_openSegment {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) {p a b : X} (hp : p ∈ openSegment a b) :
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
    change connectedComponent (⟨a, ha⟩ : ↥((({p} : Set X)ᶜ))) =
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
      exact lt_irrefl _ hqU'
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

private theorem le_degree_of_pairwise_openSegment {X : Type*} [MetricSpace X]
    (h4 : FourPoint X) (p : X) {n : ℕ} (hn : 1 < n) (f : Fin n → X)
    (hp : ∀ i j, i ≠ j → p ∈ openSegment (f i) (f j)) : n ≤ degree p := by
  let _ : NeZero n := ⟨by omega⟩
  let g : Fin n → ConnectedComponents ↥(({p} : Set X)ᶜ) := fun i =>
    ConnectedComponents.mk ⟨f i, by
      by_cases hi : i = 0
      · subst i
        have hne : (0 : Fin n) ≠ 1 := by
          intro heq
          have hval := congrArg Fin.val heq
          simp [Nat.mod_eq_of_lt hn] at hval
        simpa using (mem_openSegment_iff.mp (hp 0 1 hne)).2.1.symm
      · simpa using (mem_openSegment_iff.mp (hp i 0 hi)).2.1.symm⟩
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact components_mk_ne_of_openSegment h4 (hp i j hne) hij
  have hcard := ENat.card_le_card_of_injective hg
  change (n : ℕ∞) ≤ ENat.card (ConnectedComponents ↥(({p} : Set X)ᶜ))
  simpa only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] using hcard

private theorem enatCard_components_le_cover
    {X : Type*} [TopologicalSpace X] {S : Set X} {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → Set X) (hUpre : ∀ i, IsPreconnected (U i)) (hUne : ∀ i, (U i).Nonempty)
    (hUS : ∀ i, U i ⊆ S) (hcover : ⋃ i, U i = S) :
    ENat.card (ConnectedComponents S) ≤ ENat.card ι := by
  classical
  let p : ι → X := fun i => (hUne i).choose
  have hpU (i : ι) : p i ∈ U i := (hUne i).choose_spec
  let p' : ι → ConnectedComponents S := fun i => ConnectedComponents.mk ⟨p i, hUS i (hpU i)⟩
  have hsurj : Function.Surjective p' := by
    intro c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    have hyU : y.1 ∈ ⋃ i, U i := by rw [hcover]; exact y.2
    obtain ⟨i, hyi⟩ := mem_iUnion.mp hyU
    refine ⟨i, ?_⟩
    dsimp [p']
    rw [ConnectedComponents.coe_eq_coe]
    have hymem : y.1 ∈ connectedComponentIn S (p i) :=
      (hUpre i).subset_connectedComponentIn (hpU i) (hUS i) hyi
    rw [connectedComponentIn_eq_image (hUS i (hpU i))] at hymem
    obtain ⟨z, hz, hzy⟩ := hymem
    have hzeq : z = y := Subtype.ext hzy
    rw [← hzeq]
    exact connectedComponent_eq hz
  exact ENat.card_le_card_of_injective (Function.rightInverse_invFun hsurj).injective

private noncomputable def tentExcursion : C(unitInterval, ℝ) :=
  ⟨fun t => 2 * min (t : ℝ) (1 - (t : ℝ)), by fun_prop⟩

private theorem tentExcursion_apply_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    tentExcursion t = 2 * (t : ℝ) := by
  change 2 * min (t : ℝ) (1 - (t : ℝ)) = 2 * (t : ℝ)
  rw [min_eq_left (by linarith)]

private theorem tentExcursion_apply_of_gt {t : unitInterval} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    tentExcursion t = 2 * (1 - (t : ℝ)) := by
  change 2 * min (t : ℝ) (1 - (t : ℝ)) = 2 * (1 - (t : ℝ))
  rw [min_eq_right (by linarith)]

private theorem tentExcursion_seam : tentExcursion 0 = tentExcursion 1 := by
  norm_num [tentExcursion]

private theorem tentExcursion_base (t : unitInterval) : tentExcursion 0 ≤ tentExcursion t := by
  have hn : 0 ≤ tentExcursion t := by
    change 0 ≤ 2 * min (t : ℝ) (1 - (t : ℝ))
    exact mul_nonneg (by norm_num) (le_min t.2.1 (by linarith [t.2.2]))
  have hzero : tentExcursion 0 = 0 := by norm_num [tentExcursion]
  rw [hzero]
  exact hn

private theorem tentProjection_quarter_eq_threeQuarter :
    projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ =
      projection tentExcursion ⟨3 / 4, by norm_num, by norm_num⟩ := by
  rw [projection_eq_iff, codingDist]
  have hmin : intervalMin tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨3 / 4, by norm_num, by norm_num⟩ = 1 / 2 := by
    apply le_antisymm
    · calc
        _ ≤ tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ := intervalMin_le_left _ _ _
        _ = 1 / 2 := by rw [tentExcursion_apply_of_le (by norm_num)]; norm_num
    · apply le_intervalMin
      intro t ht
      rw [uIcc_of_le (by norm_num : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ≤
        ⟨3 / 4, by norm_num, by norm_num⟩)] at ht
      by_cases hle : (t : ℝ) ≤ 1 / 2
      · rw [tentExcursion_apply_of_le hle]
        have ht' : (1 : ℝ) / 4 ≤ t := ht.1
        linarith
      · rw [tentExcursion_apply_of_gt hle]
        have ht' : (t : ℝ) ≤ 3 / 4 := ht.2
        linarith
  rw [hmin]
  norm_num [tentExcursion]

private theorem not_localMin_tent_quarter :
    ¬ IsLocalMin tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ := by
  intro hmin
  obtain ⟨l, u, hl, hsub⟩ := (mem_nhds_iff_exists_Ioo_subset'
    ⟨0, by change (0 : ℝ) < 1 / 4; norm_num⟩
    ⟨1, by change (1 / 4 : ℝ) < 1; norm_num⟩).mp hmin
  obtain ⟨r, hlr, hrt⟩ := exists_between hl.1
  have hle : tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ≤ tentExcursion r := by
    exact hsub ⟨hlr, hrt.trans hl.2⟩
  have hlt : tentExcursion r < tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ := by
    have hrt' : (r : ℝ) < 1 / 4 := hrt
    rw [tentExcursion_apply_of_le (by linarith), tentExcursion_apply_of_le (by norm_num)]
    norm_num
    linarith
  exact (not_le_of_gt hlt) hle

private theorem tent_hbelow_peak :
    ∀ ⦃a b : unitInterval⦄, a < ⟨1 / 2, by norm_num, by norm_num⟩ →
      ⟨1 / 2, by norm_num, by norm_num⟩ < b →
        (∃ s ∈ Ioo a ⟨1 / 2, by norm_num, by norm_num⟩,
          tentExcursion s < tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩) ∧
        (∃ u ∈ Ioo ⟨1 / 2, by norm_num, by norm_num⟩ b,
          tentExcursion u < tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩) := by
  intro a b ha hb
  have hpeak : tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
    norm_num [tentExcursion]
  constructor
  · obtain ⟨s, has, hst⟩ := exists_between ha
    refine ⟨s, ⟨has, hst⟩, ?_⟩
    have hst' : (s : ℝ) < 1 / 2 := hst
    rw [hpeak, tentExcursion_apply_of_le hst'.le]
    linarith
  · obtain ⟨u, htu, hub⟩ := exists_between hb
    refine ⟨u, ⟨htu, hub⟩, ?_⟩
    have htu' : (1 : ℝ) / 2 < u := htu
    rw [hpeak, tentExcursion_apply_of_gt (by linarith)]
    linarith

private theorem tent_peak_leaf_and_fibre :
    degree (projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩) = 1 ∧
      ∀ s : unitInterval,
        projection tentExcursion s =
            projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩ →
          s = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  exact degree_eq_one_and_eq_of_projection_eq_of_twoSided_below tentExcursion
    tentExcursion_seam tentExcursion_base ⟨1 / 2, by norm_num, by norm_num⟩
    ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩
    tent_hbelow_peak

private theorem projection_value_eq (e : C(unitInterval, ℝ)) {s t : unitInterval}
    (hst : projection e s = projection e t) : e s = e t := by
  have hd : codingDist e s t = 0 := (projection_eq_iff e s t).mp hst
  have hmins := intervalMin_le_left e s t
  have hmint := intervalMin_le_right e s t
  rw [codingDist] at hd
  linarith

private theorem tent_fibre (s : unitInterval)
    (hs : projection tentExcursion s =
      projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩) :
    s = ⟨1 / 4, by norm_num, by norm_num⟩ ∨
      s = ⟨3 / 4, by norm_num, by norm_num⟩ := by
  have hvalue := projection_value_eq tentExcursion hs
  have hquarter : tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ = 1 / 2 := by
    rw [tentExcursion_apply_of_le (by norm_num)]
    norm_num
  rw [hquarter] at hvalue
  by_cases ht : (s : ℝ) ≤ 1 / 2
  · left
    apply Subtype.ext
    rw [tentExcursion_apply_of_le ht] at hvalue
    change (s : ℝ) = 1 / 4
    linarith
  · right
    apply Subtype.ext
    rw [tentExcursion_apply_of_gt ht] at hvalue
    change (s : ℝ) = 3 / 4
    linarith

private theorem tent_nonnegative (t : unitInterval) : 0 ≤ tentExcursion t := by
  change 0 ≤ 2 * min (t : ℝ) (1 - (t : ℝ))
  exact mul_nonneg (by norm_num) (le_min t.2.1 (by linarith [t.2.2]))

private theorem tent_min_quarter_peak :
    intervalMin tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 := by
  apply le_antisymm
  · calc
      _ ≤ tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ := intervalMin_le_left _ _ _
      _ = 1 / 2 := by rw [tentExcursion_apply_of_le (by norm_num)]; norm_num
  · apply le_intervalMin
    intro t ht
    rw [uIcc_of_le (by norm_num : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ≤
      ⟨1 / 2, by norm_num, by norm_num⟩)] at ht
    have ht0 : (1 : ℝ) / 4 ≤ t := ht.1
    have ht1 : (t : ℝ) ≤ 1 / 2 := ht.2
    rw [tentExcursion_apply_of_le ht1]
    linarith

private theorem tent_quarter_mem_openSegment :
    projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ ∈
      openSegment (Coding.root tentExcursion)
        (projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have h0 : tentExcursion 0 = 0 := by norm_num [tentExcursion]
  have hdist (t : unitInterval) : dist (Coding.root tentExcursion) (projection tentExcursion t) =
      tentExcursion t := dist_root_projection tentExcursion tent_nonnegative h0 t
  rw [mem_openSegment_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_segment_iff]
    change dist (Coding.root tentExcursion) _ + _ = dist (Coding.root tentExcursion) _
    rw [hdist, hdist, dist_projection, codingDist, tent_min_quarter_peak]
    norm_num [tentExcursion]
  · intro heq
    have hd := hdist ⟨1 / 4, by norm_num, by norm_num⟩
    rw [heq, dist_self] at hd
    norm_num [tentExcursion] at hd
  · intro heq
    have hd : dist (projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩)
        (projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩) = 1 / 2 := by
      rw [dist_projection, codingDist, tent_min_quarter_peak]
      norm_num [tentExcursion]
    rw [heq, dist_self] at hd
    norm_num at hd

private theorem tent_quarter_degree : degree
    (projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩) = 2 := by
  let x := projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩
  have hroot : projection tentExcursion 0 = projection tentExcursion 1 :=
    projection_zero_eq_one tentExcursion tent_nonnegative (by norm_num [tentExcursion])
      (by norm_num [tentExcursion])
  let U : Fin 2 → Set (Space tentExcursion) := fun i =>
    if i = 0 then
      projection tentExcursion '' Ico 0 ⟨1 / 4, by norm_num, by norm_num⟩ ∪
        projection tentExcursion '' Ioc ⟨3 / 4, by norm_num, by norm_num⟩ 1
    else projection tentExcursion '' Ioo ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨3 / 4, by norm_num, by norm_num⟩
  have hUpre : ∀ i, IsPreconnected (U i) := by
    intro i
    by_cases hi : i = 0
    · simp only [U, ite_eq_left hi]
      exact (isPreconnected_Ico.image _ (continuous_projection _).continuousOn).union'
        ⟨projection tentExcursion 0,
          ⟨⟨0, ⟨le_rfl, by change (0 : ℝ) < 1 / 4; norm_num⟩, rfl⟩,
            ⟨1, ⟨by change (3 / 4 : ℝ) < 1; norm_num, le_rfl⟩, hroot.symm⟩⟩⟩
        (isPreconnected_Ioc.image _ (continuous_projection _).continuousOn)
    · simp only [U, ite_eq_right hi]
      exact isPreconnected_Ioo.image _ (continuous_projection _).continuousOn
  have hUne : ∀ i, (U i).Nonempty := by
    intro i
    by_cases hi : i = 0
    · exact ⟨projection tentExcursion 0, by
        simp only [U, ite_eq_left hi]
        exact Or.inl ⟨0, ⟨le_rfl, by change (0 : ℝ) < 1 / 4; norm_num⟩, rfl⟩⟩
    · exact ⟨projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩, by
        simp only [U, ite_eq_right hi]
        exact ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨by change (1 / 4 : ℝ) < 1 / 2; norm_num,
            by change (1 / 2 : ℝ) < 3 / 4; norm_num⟩, rfl⟩⟩
  have hUS : ∀ i, U i ⊆ ({x} : Set (Space tentExcursion))ᶜ := by
    intro i y hy
    change y ≠ x
    intro hyx
    by_cases hi : i = 0
    · simp only [U, ite_eq_left hi] at hy
      rcases hy with ⟨s, hs, hsy⟩ | ⟨s, hs, hsy⟩
      · have hsf := tent_fibre s (show projection tentExcursion s = x from hsy.trans hyx)
        rcases hsf with rfl | rfl <;> norm_num at hs
      · have hsf := tent_fibre s (show projection tentExcursion s = x from hsy.trans hyx)
        rcases hsf with rfl | rfl <;> norm_num at hs
    · simp only [U, ite_eq_right hi] at hy
      obtain ⟨s, hs, hsy⟩ := hy
      have hsf := tent_fibre s (show projection tentExcursion s = x from hsy.trans hyx)
      rcases hsf with rfl | rfl <;> norm_num at hs
  have hcover : ⋃ i, U i = ({x} : Set (Space tentExcursion))ᶜ := by
    apply Set.Subset.antisymm
    · exact iUnion_subset hUS
    · intro y hy
      obtain ⟨s, rfl⟩ := projection_surjective tentExcursion y
      by_cases hs0 : s < ⟨1 / 4, by norm_num, by norm_num⟩
      · refine mem_iUnion.mpr ⟨0, ?_⟩
        simp only [U, ite_eq_left rfl]
        exact Or.inl ⟨s, ⟨s.2.1, hs0⟩, rfl⟩
      by_cases hs1 : ⟨3 / 4, by norm_num, by norm_num⟩ < s
      · refine mem_iUnion.mpr ⟨0, ?_⟩
        simp only [U, ite_eq_left rfl]
        exact Or.inr ⟨s, ⟨hs1, s.2.2⟩, rfl⟩
      refine mem_iUnion.mpr ⟨1, ?_⟩
      simp only [U, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      refine ⟨s, ⟨lt_of_le_of_ne (le_of_not_gt hs0) ?_,
        lt_of_le_of_ne (le_of_not_gt hs1) ?_⟩, rfl⟩
      · intro heq
        apply hy
        simp only [mem_singleton_iff]
        change projection tentExcursion s =
          projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩
        rw [← heq]
      · intro heq
        apply hy
        simp only [mem_singleton_iff]
        calc
          projection tentExcursion s =
              projection tentExcursion ⟨3 / 4, by norm_num, by norm_num⟩ := by rw [heq]
          _ = projection tentExcursion ⟨1 / 4, by norm_num, by norm_num⟩ :=
            tentProjection_quarter_eq_threeQuarter.symm
          _ = x := rfl
  have hupper : degree x ≤ 2 := by
    change ENat.card (ConnectedComponents ↥(({x} : Set (Space tentExcursion))ᶜ)) ≤ 2
    calc
      _ ≤ ENat.card (Fin 2) := enatCard_components_le_cover U hUpre hUne hUS hcover
      _ = 2 := by simp [ENat.card_eq_coe_fintype_card]
  have hlower : 2 ≤ degree x := by
    let f : Fin 2 → Space tentExcursion := fun i =>
      if i = 0 then Coding.root tentExcursion else
        projection tentExcursion ⟨1 / 2, by norm_num, by norm_num⟩
    apply le_degree_of_pairwise_openSegment (Coding.fourPoint tentExcursion) x (by decide) f
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, f, x,
      Fin.reduceFinMk, ne_eq, not_true_eq_false, reduceIte]
    · exact tent_quarter_mem_openSegment
    · rw [RealTree.openSegment_symm]
      exact tent_quarter_mem_openSegment
  exact le_antisymm hupper hlower

private noncomputable def branchExcursion : C(unitInterval, ℝ) :=
  ⟨fun t => if (t : ℝ) ≤ 1 / 2 then min (4 * (t : ℝ)) (3 / 2 - 2 * (t : ℝ))
    else min (4 * (1 - (t : ℝ))) (3 / 2 - 2 * (1 - (t : ℝ))), by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
    intro x hx
    have hx' : (x : ℝ) = 1 / 2 := hx
    norm_num [hx']⟩

private theorem branchExcursion_apply_of_le {t : unitInterval} (ht : (t : ℝ) ≤ 1 / 2) :
    branchExcursion t = min (4 * (t : ℝ)) (3 / 2 - 2 * (t : ℝ)) := by
  simp only [branchExcursion, ContinuousMap.coe_mk, ite_eq_left ht]

private theorem branchExcursion_apply_of_gt {t : unitInterval} (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    branchExcursion t = min (4 * (1 - (t : ℝ))) (3 / 2 - 2 * (1 - (t : ℝ))) := by
  simp only [branchExcursion, ContinuousMap.coe_mk, ite_eq_right ht]

private theorem branchExcursion_zero : branchExcursion 0 = 0 := by
  norm_num [branchExcursion]

private theorem branchExcursion_one : branchExcursion 1 = 0 := by
  norm_num [branchExcursion]

private theorem branchExcursion_pos (t : unitInterval) (ht : t ∈ Ioo 0 1) :
    0 < branchExcursion t := by
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · rw [branchExcursion_apply_of_le hle]
    exact lt_min (by linarith) (by linarith)
  · rw [branchExcursion_apply_of_gt hle]
    exact lt_min (by linarith) (by linarith)

private theorem branchExcursion_half : branchExcursion
    ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 := by
  rw [branchExcursion_apply_of_le (by norm_num)]
  norm_num

private theorem branchExcursion_localMin_half :
    IsLocalMin branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ := by
  filter_upwards [Ioo_mem_nhds
    (show (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) <
      ⟨1 / 2, by norm_num, by norm_num⟩ by change (1 / 4 : ℝ) < 1 / 2; norm_num)
    (show (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) <
      ⟨3 / 4, by norm_num, by norm_num⟩ by change (1 / 2 : ℝ) < 3 / 4; norm_num)] with t ht
  have ht0 : (1 : ℝ) / 4 < t := ht.1
  have ht1 : (t : ℝ) < 3 / 4 := ht.2
  rw [branchExcursion_half]
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · rw [branchExcursion_apply_of_le hle]
    exact le_min (by linarith) (by linarith)
  · rw [branchExcursion_apply_of_gt hle]
    exact le_min (by linarith) (by linarith)

private theorem branchExcursion_localMin_eq_half (t : unitInterval) (ht : t ∈ Ioo 0 1)
    (hmin : IsLocalMin branchExcursion t) : t = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  obtain ⟨l, u, hl, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset' ⟨0, ht.1⟩ ⟨1, ht.2⟩).mp hmin
  have ht0 : (0 : ℝ) < t := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  by_contra hne
  have hne' : (t : ℝ) ≠ 1 / 2 := by
    intro heq
    apply hne
    exact Subtype.ext heq
  rcases lt_or_gt_of_ne hne' with hthalf | hthalf
  · by_cases htquarter : (t : ℝ) < 1 / 4
    · obtain ⟨r, hlr, hrt⟩ := exists_between hl.1
      have hrt' : (r : ℝ) < t := hrt
      have hrle : (r : ℝ) ≤ 1 / 2 := by linarith
      have hvalue : branchExcursion r < branchExcursion t := by
        rw [branchExcursion_apply_of_le hrle, branchExcursion_apply_of_le (by linarith),
          min_eq_left (by linarith), min_eq_left (by linarith)]
        linarith
      exact (not_le_of_gt hvalue) (hsub ⟨hlr, hrt.trans hl.2⟩)
    · obtain ⟨r, htr, hru⟩ := exists_between
        (show t < min u ⟨1 / 2, by norm_num, by norm_num⟩ from lt_min hl.2 (by exact hthalf))
      have htquarter' : (1 : ℝ) / 4 ≤ t := le_of_not_gt htquarter
      have hruHalf : (r : ℝ) < 1 / 2 :=
        hru.trans_le (min_le_right _ _)
      have hruU : r < u := hru.trans_le (min_le_left _ _)
      have hrle : (r : ℝ) ≤ 1 / 2 := hruHalf.le
      have htr' : (t : ℝ) < r := htr
      have hvalue : branchExcursion r < branchExcursion t := by
        rw [branchExcursion_apply_of_le hrle, branchExcursion_apply_of_le (by linarith),
          min_eq_right (by linarith),
          min_eq_right (by linarith)]
        linarith
      exact (not_le_of_gt hvalue) (hsub ⟨hl.1.trans htr, hruU⟩)
  · by_cases htthree : (t : ℝ) < 3 / 4
    · obtain ⟨r, hlr, hrt⟩ := exists_between
        (show max l ⟨1 / 2, by norm_num, by norm_num⟩ < t from max_lt hl.1 (by exact hthalf))
      have hrHalf : (1 : ℝ) / 2 < r :=
        (le_max_right _ _).trans_lt hlr
      have hrl : l < r := (le_max_left _ _).trans_lt hlr
      have hrgt : ¬ (r : ℝ) ≤ 1 / 2 := by linarith
      have hrt' : (r : ℝ) < t := hrt
      have hvalue : branchExcursion r < branchExcursion t := by
        rw [branchExcursion_apply_of_gt hrgt, branchExcursion_apply_of_gt (by linarith),
          min_eq_right (by linarith),
          min_eq_right (by linarith)]
        linarith
      exact (not_le_of_gt hvalue) (hsub ⟨hrl, hrt.trans hl.2⟩)
    · obtain ⟨r, htr, hru⟩ := exists_between hl.2
      have htr' : (t : ℝ) < r := htr
      have hrgt : ¬ (r : ℝ) ≤ 1 / 2 := by linarith
      have hvalue : branchExcursion r < branchExcursion t := by
        rw [branchExcursion_apply_of_gt hrgt, branchExcursion_apply_of_gt (by linarith),
          min_eq_left (by linarith), min_eq_left (by linarith)]
        linarith
      exact (not_le_of_gt hvalue) (hsub ⟨hl.1.trans htr, hru⟩)

private theorem branchExcursion_hmin :
    ∀ ⦃s t : unitInterval⦄, s ∈ Ioo 0 1 → t ∈ Ioo 0 1 →
      IsLocalMin branchExcursion s → IsLocalMin branchExcursion t →
        branchExcursion s = branchExcursion t → s = t := by
  intro s t hs ht hms hmt _
  rw [branchExcursion_localMin_eq_half s hs hms, branchExcursion_localMin_eq_half t ht hmt]

private theorem half_le_branchExcursion_left {t : unitInterval}
    (ht0 : (1 : ℝ) / 8 ≤ t) (ht1 : (t : ℝ) ≤ 1 / 2) : 1 / 2 ≤ branchExcursion t := by
  rw [branchExcursion_apply_of_le ht1]
  by_cases htq : (t : ℝ) ≤ 1 / 4
  · exact le_min (by linarith) (by linarith)
  · rw [min_eq_right (by linarith)]
    linarith

private theorem half_le_branchExcursion_right {t : unitInterval}
    (ht0 : (1 : ℝ) / 2 ≤ t) (ht1 : (t : ℝ) ≤ 7 / 8) : 1 / 2 ≤ branchExcursion t := by
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · exact half_le_branchExcursion_left (by linarith) hle
  rw [branchExcursion_apply_of_gt hle]
  by_cases htq : (3 : ℝ) / 4 ≤ t
  · exact le_min (by linarith) (by linarith)
  · rw [min_eq_right (by linarith)]
    linarith

private theorem branchExcursion_eighth : branchExcursion
    ⟨1 / 8, by norm_num, by norm_num⟩ = 1 / 2 := by
  rw [branchExcursion_apply_of_le (by norm_num)]
  norm_num

private theorem branchExcursion_sevenEighth : branchExcursion
    ⟨7 / 8, by norm_num, by norm_num⟩ = 1 / 2 := by
  rw [branchExcursion_apply_of_gt (by norm_num)]
  norm_num

private theorem branchExcursion_quarter : branchExcursion
    ⟨1 / 4, by norm_num, by norm_num⟩ = 1 := by
  rw [branchExcursion_apply_of_le (by norm_num)]
  norm_num

private theorem branchExcursion_threeQuarter : branchExcursion
    ⟨3 / 4, by norm_num, by norm_num⟩ = 1 := by
  rw [branchExcursion_apply_of_gt (by norm_num)]
  norm_num

private theorem branch_intervalMin_left_eq_half {a b : unitInterval}
    (ha : (1 : ℝ) / 8 ≤ a) (hb : (b : ℝ) ≤ 1 / 2) (hab : a ≤ b)
    (hval : branchExcursion a = 1 / 2 ∨ branchExcursion b = 1 / 2) :
    intervalMin branchExcursion a b = 1 / 2 := by
  apply le_antisymm
  · rcases hval with hval | hval
    · exact (intervalMin_le_left _ _ _).trans_eq hval
    · exact (intervalMin_le_right _ _ _).trans_eq hval
  · apply le_intervalMin
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : (1 : ℝ) / 8 ≤ t := ha.trans (show (a : ℝ) ≤ t from ht.1)
    have ht1 : (t : ℝ) ≤ 1 / 2 := (show (t : ℝ) ≤ b from ht.2).trans hb
    exact half_le_branchExcursion_left ht0 ht1

private theorem branch_intervalMin_right_eq_half {a b : unitInterval}
    (ha : (1 : ℝ) / 2 ≤ a) (hb : (b : ℝ) ≤ 7 / 8) (hab : a ≤ b)
    (hval : branchExcursion a = 1 / 2 ∨ branchExcursion b = 1 / 2) :
    intervalMin branchExcursion a b = 1 / 2 := by
  apply le_antisymm
  · rcases hval with hval | hval
    · exact (intervalMin_le_left _ _ _).trans_eq hval
    · exact (intervalMin_le_right _ _ _).trans_eq hval
  · apply le_intervalMin
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : (1 : ℝ) / 2 ≤ t := ha.trans (show (a : ℝ) ≤ t from ht.1)
    have ht1 : (t : ℝ) ≤ 7 / 8 := (show (t : ℝ) ≤ b from ht.2).trans hb
    exact half_le_branchExcursion_right ht0 ht1

private theorem branch_intervalMin_quarter_threeQuarter :
    intervalMin branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨3 / 4, by norm_num, by norm_num⟩ = 1 / 2 := by
  apply le_antisymm
  · have hmem : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ uIcc
        ⟨1 / 4, by norm_num, by norm_num⟩ ⟨3 / 4, by norm_num, by norm_num⟩ := by
      rw [uIcc_of_le (by norm_num)]
      exact ⟨by norm_num, by norm_num⟩
    exact (intervalMin_le _ _ _ hmem).trans_eq branchExcursion_half
  · apply le_intervalMin
    intro t ht
    rw [uIcc_of_le (by norm_num : (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) ≤
      ⟨3 / 4, by norm_num, by norm_num⟩)] at ht
    have ht0 : (1 : ℝ) / 4 ≤ t := ht.1
    have ht1 : (t : ℝ) ≤ 3 / 4 := ht.2
    by_cases hle : (t : ℝ) ≤ 1 / 2
    · exact half_le_branchExcursion_left (by linarith) hle
    · exact half_le_branchExcursion_right (by linarith) (by linarith)

private theorem branchProjection_representatives :
    projection branchExcursion ⟨1 / 8, by norm_num, by norm_num⟩ =
        projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ =
        projection branchExcursion ⟨7 / 8, by norm_num, by norm_num⟩ := by
  have hleft : intervalMin branchExcursion ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 :=
    branch_intervalMin_left_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inr branchExcursion_half)
  have hright : intervalMin branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨7 / 8, by norm_num, by norm_num⟩ = 1 / 2 :=
    branch_intervalMin_right_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inl branchExcursion_half)
  constructor
  · rw [projection_eq_iff, codingDist, hleft, branchExcursion_eighth, branchExcursion_half]
    norm_num
  · rw [projection_eq_iff, codingDist, hright, branchExcursion_sevenEighth,
      branchExcursion_half]
    norm_num

private theorem branch_representative_times_distinct :
    (⟨1 / 8, by norm_num, by norm_num⟩ : unitInterval) ≠
        ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      (⟨1 / 8, by norm_num, by norm_num⟩ : unitInterval) ≠
        ⟨7 / 8, by norm_num, by norm_num⟩ ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠
        ⟨7 / 8, by norm_num, by norm_num⟩ := by
  norm_num [Subtype.ext_iff]

private theorem branchExcursion_nonnegative (t : unitInterval) : 0 ≤ branchExcursion t := by
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [branchExcursion_zero]
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [branchExcursion_one]
  exact (branchExcursion_pos t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
    lt_of_le_of_ne t.2.2 ht1⟩).le

private theorem branch_root_dist (t : unitInterval) :
    dist (Coding.root branchExcursion) (projection branchExcursion t) = branchExcursion t :=
  dist_root_projection branchExcursion branchExcursion_nonnegative branchExcursion_zero t

private theorem branch_dist_eighth_quarter : dist
    (projection branchExcursion ⟨1 / 8, by norm_num, by norm_num⟩)
    (projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩) = 1 / 2 := by
  have hmin : intervalMin branchExcursion ⟨1 / 8, by norm_num, by norm_num⟩
      ⟨1 / 4, by norm_num, by norm_num⟩ = 1 / 2 :=
    branch_intervalMin_left_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inl branchExcursion_eighth)
  rw [dist_projection, codingDist, hmin, branchExcursion_eighth, branchExcursion_quarter]
  norm_num

private theorem branch_dist_sevenEighth_threeQuarter : dist
    (projection branchExcursion ⟨7 / 8, by norm_num, by norm_num⟩)
    (projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩) = 1 / 2 := by
  have hmin : intervalMin branchExcursion ⟨7 / 8, by norm_num, by norm_num⟩
      ⟨3 / 4, by norm_num, by norm_num⟩ = 1 / 2 := by
    rw [intervalMin_comm]
    exact branch_intervalMin_right_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inr branchExcursion_sevenEighth)
  rw [dist_projection, codingDist, hmin, branchExcursion_sevenEighth,
    branchExcursion_threeQuarter]
  norm_num

private theorem branch_dist_quarter_half : dist
    (projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩)
    (projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩) = 1 / 2 := by
  have hmin : intervalMin branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩
      ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 2 :=
    branch_intervalMin_left_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inr branchExcursion_half)
  rw [dist_projection, codingDist, hmin, branchExcursion_quarter, branchExcursion_half]
  norm_num

private theorem branch_dist_half_threeQuarter : dist
    (projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩)
    (projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩) = 1 / 2 := by
  have hmin : intervalMin branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩
      ⟨3 / 4, by norm_num, by norm_num⟩ = 1 / 2 :=
    branch_intervalMin_right_eq_half (by norm_num) (by norm_num) (by norm_num)
      (Or.inl branchExcursion_half)
  rw [dist_projection, codingDist, hmin, branchExcursion_half, branchExcursion_threeQuarter]
  norm_num

private theorem branch_dist_quarter_threeQuarter : dist
    (projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩)
    (projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩) = 1 := by
  rw [dist_projection, codingDist, branch_intervalMin_quarter_threeQuarter,
    branchExcursion_quarter, branchExcursion_threeQuarter]
  norm_num

private theorem mem_openSegment_of_dist_sum {X : Type*} [MetricSpace X] {x a b : X}
    (hsum : dist a x + dist x b = dist a b) (hax : 0 < dist a x) (hxb : 0 < dist x b) :
    x ∈ openSegment a b := by
  rw [mem_openSegment_iff]
  exact ⟨hsum, (dist_pos.mp hax).symm, dist_pos.mp hxb⟩

private theorem branch_left_arm :
    projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∈
      openSegment (Coding.root branchExcursion)
        (projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩) := by
  rw [← branchProjection_representatives.1]
  apply mem_openSegment_of_dist_sum
  · rw [branch_root_dist, branch_root_dist, branch_dist_eighth_quarter,
      branchExcursion_eighth, branchExcursion_quarter]
    norm_num
  · rw [branch_root_dist, branchExcursion_eighth]
    norm_num
  · rw [branch_dist_eighth_quarter]
    norm_num

private theorem branch_right_arm :
    projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∈
      openSegment (Coding.root branchExcursion)
        (projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩) := by
  rw [branchProjection_representatives.2]
  apply mem_openSegment_of_dist_sum
  · rw [branch_root_dist, branch_root_dist, branch_dist_sevenEighth_threeQuarter,
      branchExcursion_sevenEighth, branchExcursion_threeQuarter]
    norm_num
  · rw [branch_root_dist, branchExcursion_sevenEighth]
    norm_num
  · rw [branch_dist_sevenEighth_threeQuarter]
    norm_num

private theorem branch_middle_arm :
    projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩ ∈
      openSegment (projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩)
        (projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩) := by
  apply mem_openSegment_of_dist_sum
  · rw [branch_dist_quarter_half, branch_dist_half_threeQuarter,
      branch_dist_quarter_threeQuarter]
    norm_num
  · rw [branch_dist_quarter_half]
    norm_num
  · rw [branch_dist_half_threeQuarter]
    norm_num

private theorem branch_point_degree : degree
    (projection branchExcursion ⟨1 / 2, by norm_num, by norm_num⟩) = 3 := by
  apply le_antisymm
  · exact degree_le_three_of_distinct_interior_localMin branchExcursion branchExcursion_zero
      branchExcursion_one branchExcursion_pos branchExcursion_hmin _
  · let f : Fin 3 → Space branchExcursion := fun i =>
      if i = 0 then Coding.root branchExcursion else if i = 1 then
        projection branchExcursion ⟨1 / 4, by norm_num, by norm_num⟩ else
        projection branchExcursion ⟨3 / 4, by norm_num, by norm_num⟩
    apply le_degree_of_pairwise_openSegment (Coding.fourPoint branchExcursion) _ (by decide) f
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, f,
      Fin.reduceFinMk, ne_eq, not_true_eq_false, reduceIte]
    · exact branch_left_arm
    · exact branch_right_arm
    · rw [RealTree.openSegment_symm]
      exact branch_left_arm
    · exact branch_middle_arm
    · rw [RealTree.openSegment_symm]
      exact branch_right_arm
    · rw [RealTree.openSegment_symm]
      exact branch_middle_arm

end BGW.ContinuumTrees.Coding
