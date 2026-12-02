/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Auxiliary finite-cardinality arguments for mass partitions

The private declarations in this module implement decreasing rearrangements by finite rank
positions on positive masses. They use no countability assumption on the ambient index type.
-/

@[expose] public section

noncomputable section

open scoped Classical ENNReal ENat NNReal lp

open Set Filter Function

namespace BGW.Probability.MassPartitionRank

private def exc {ι : Type*} (m : ι → ℝ≥0) (r : ℝ≥0) : ℕ∞ :=
  {i | r < m i}.encard

private def rank {ι : Type*} (m : ι → ℝ≥0) (k : ℕ) : ℝ≥0 :=
  sInf {r | exc m r < (k : ℕ∞) + 1}

private def greater {ι : Type*} (m : ι → ℝ≥0) (i : ι) : Set ι :=
  {j | m i < m j}

private def equalBefore {ι : Type*} (m : ι → ℝ≥0) (i : ι) : Set ι :=
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  {j | m j = m i ∧ j < i}

private def equalAt {ι : Type*} (m : ι → ℝ≥0) (i : ι) : Set ι :=
  {j | m j = m i}

private def rankPosition {ι : Type*} (m : ι → ℝ≥0) (i : ι) : ℕ :=
  (greater m i).ncard + (equalBefore m i).ncard

private theorem finite_le_set {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {r : ℝ≥0} (hr : 0 < r) : {i | r ≤ m i}.Finite := by
  have h := (NNReal.tendsto_cofinite_zero_of_summable hm).eventually (Iio_mem_nhds hr)
  simpa only [not_lt] using Filter.eventually_cofinite.1 h

private theorem finite_greater {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {i : ι} (hi : 0 < m i) : (greater m i).Finite := by
  apply (finite_le_set hm hi).subset
  intro j hj
  exact hj.le

private theorem finite_equalAt {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {i : ι} (hi : 0 < m i) : (equalAt m i).Finite := by
  apply (finite_le_set hm hi).subset
  intro j hj
  exact hj.ge

private theorem finite_equalBefore {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {i : ι} (hi : 0 < m i) : (equalBefore m i).Finite := by
  apply (finite_equalAt hm hi).subset
  intro j hj
  exact hj.1

private theorem union_greater_equal_subset {ι : Type*} (m : ι → ℝ≥0) (i : ι) :
    greater m i ∪ equalAt m i ⊆ {j | m i ≤ m j} := by
  intro j hj
  rcases hj with hj | hj
  · exact hj.le
  · exact hj.ge

private theorem ncard_equalBefore_add_one_le {ι : Type*} (m : ι → ℝ≥0) (i : ι)
    (hm : Summable m) (hi : 0 < m i) :
    (equalBefore m i).ncard + 1 ≤ (equalAt m i).ncard := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hnot : i ∉ equalBefore m i := by simp [equalBefore]
  have hsub : insert i (equalBefore m i) ⊆ equalAt m i := by
    intro j hj
    rcases hj with rfl | hj
    · rfl
    · exact hj.1
  rw [← ncard_insert_of_notMem hnot (finite_equalBefore hm hi)]
  exact ncard_le_ncard hsub (finite_equalAt hm hi)

private theorem position_add_one_le_greater {ι : Type*} (m : ι → ℝ≥0) {i j : ι}
    (hm : Summable m) (hi : 0 < m i) (hj : 0 < m j) (hij : m i < m j) :
    rankPosition m j + 1 ≤ (greater m i).ncard := by
  have hdisj : Disjoint (greater m j) (equalAt m j) := by
    simp only [Set.disjoint_left, greater, equalAt, Set.mem_ofPred_eq]
    intro a ha hja
    exact ha.ne hja.symm
  have hsub : greater m j ∪ equalAt m j ⊆ greater m i := by
    intro a ha
    rcases ha with ha | ha
    · exact hij.trans ha
    · exact hij.trans_le ha.ge
  calc
    rankPosition m j + 1 = (greater m j).ncard + ((equalBefore m j).ncard + 1) := by
      simp only [rankPosition, Nat.add_assoc]
    _ ≤ (greater m j).ncard + (equalAt m j).ncard :=
      Nat.add_le_add_left (ncard_equalBefore_add_one_le m j hm hj) _
    _ = (greater m j ∪ equalAt m j).ncard :=
      (ncard_union_eq hdisj (finite_greater hm hj) (finite_equalAt hm hj)).symm
    _ ≤ (greater m i).ncard := ncard_le_ncard hsub (finite_greater hm hi)

private theorem rankPosition_lt_of_mass_lt {ι : Type*} (m : ι → ℝ≥0) {i j : ι}
    (hm : Summable m) (hi : 0 < m i) (hj : 0 < m j) (hij : m i < m j) :
    rankPosition m j < rankPosition m i := by
  have h := (position_add_one_le_greater m hm hi hj hij).trans
    (Nat.le_add_right (greater m i).ncard (equalBefore m i).ncard)
  unfold rankPosition at h ⊢
  omega

private theorem rankPosition_lt_of_equal_lt {ι : Type*} (m : ι → ℝ≥0) {i j : ι}
    (hm : Summable m) (hi : 0 < m i) (hij : m i = m j) (hij' : WellOrderingRel i j) :
    rankPosition m i < rankPosition m j := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hg : greater m i = greater m j := by simp only [greater, hij]
  have hsub : equalBefore m i ⊆ equalBefore m j := by
    intro a ha
    exact ⟨ha.1.trans hij, ha.2.trans hij'⟩
  have hnot : i ∉ equalBefore m i := by
    intro h
    exact (lt_irrefl i) h.2
  have hmem : i ∈ equalBefore m j := by
    exact ⟨hij, hij'⟩
  have hss : equalBefore m i ⊂ equalBefore m j :=
    ⟨hsub, fun heq => hnot (heq hmem)⟩
  have hcard := ncard_lt_ncard hss (finite_equalBefore hm (hij ▸ hi))
  simp only [rankPosition, hg]
  omega

private theorem rankPosition_inj {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    :
    Set.InjOn (rankPosition m) {i | 0 < m i} := by
  intro i hi j hj heq
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  rcases lt_trichotomy (m i) (m j) with hmij | hmij | hmij
  · have := rankPosition_lt_of_mass_lt m hm hi hj hmij
    omega
  · rcases lt_trichotomy i j with hij | hij | hij
    · have := rankPosition_lt_of_equal_lt m hm hi hmij hij
      omega
    · exact hij
    · have := rankPosition_lt_of_equal_lt m hm hj hmij.symm hij
      omega
  · have := rankPosition_lt_of_mass_lt m hm hj hi hmij
    omega

private theorem rankPosition_eq_rank {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {i : ι} (hi : 0 < m i) : rank m (rankPosition m i) = m i := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hmem : exc m (m i) < (rankPosition m i : ℕ∞) + 1 := by
    change (greater m i).encard < (rankPosition m i : ℕ∞) + 1
    rw [← (finite_greater hm hi).cast_ncard_eq]
    exact ENat.natCast_lt_natCast.2 (by simp only [rankPosition]; omega)
  unfold rank
  apply le_antisymm
  · exact csInf_le' hmem
  · apply (le_csInf_iff' ⟨m i, hmem⟩).2
    intro r hr
    by_contra hmri
    have hri : r < m i := lt_of_not_ge hmri
    have hdisj : Disjoint (greater m i) (equalAt m i) := by
      simp only [Set.disjoint_left, greater, equalAt, Set.mem_ofPred_eq]
      intro a ha hja
      exact ha.ne hja.symm
    have hsub : greater m i ∪ equalAt m i ⊆ {j | r < m j} := by
      intro j hj
      rcases hj with hj | hj
      · exact hri.trans hj
      · change r < m j
        rw [hj]
        exact hri
    have hcard : rankPosition m i + 1 ≤ (greater m i ∪ equalAt m i).ncard := by
      rw [ncard_union_eq hdisj (finite_greater hm hi) (finite_equalAt hm hi)]
      have h := ncard_equalBefore_add_one_le m i hm hi
      simp only [rankPosition]
      omega
    have henc : ((greater m i ∪ equalAt m i).ncard : ℕ∞) ≤ exc m r := by
      rw [((finite_greater hm hi).union (finite_equalAt hm hi)).cast_ncard_eq]
      exact encard_mono hsub
    have hlt : (rankPosition m i : ℕ∞) + 1 ≤ exc m r :=
      calc
        (rankPosition m i : ℕ∞) + 1 = ((rankPosition m i + 1 : ℕ) : ℕ∞) := by norm_num
        _ ≤ ((greater m i ∪ equalAt m i).ncard : ℕ∞) := ENat.natCast_le_natCast.2 hcard
        _ ≤ exc m r := henc
    exact (not_le_of_gt hr) hlt

private theorem rankPosition_lt_ncard {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {a : ℝ≥0} (ha : 0 < a) {i : ι} (hi : i ∈ {j | a < m j}) :
    rankPosition m i < {j | a < m j}.ncard := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hi' : 0 < m i := ha.trans hi
  have hdisj : Disjoint (greater m i) (equalBefore m i) := by
    simp only [Set.disjoint_left, greater, equalBefore, Set.mem_ofPred_eq]
    intro j hj hji
    exact hj.ne hji.1.symm
  have hsub : greater m i ∪ equalBefore m i ⊆ {j | a < m j} := by
    intro j hj
    rcases hj with hj | hj
    · exact hi.trans hj
    · change a < m j
      rw [hj.1]
      exact hi
  have hnot : i ∉ greater m i ∪ equalBefore m i := by
    simp [greater, equalBefore]
  have hmem : i ∈ {j | a < m j} := hi
  have hss : greater m i ∪ equalBefore m i ⊂ {j | a < m j} :=
    ⟨hsub, fun heq => hnot (heq hmem)⟩
  have hfin : {j | a < m j}.Finite :=
    (finite_le_set hm ha).subset (fun _ h => h.le)
  have hcard := ncard_lt_ncard hss hfin
  rwa [ncard_union_eq hdisj (finite_greater hm hi') (finite_equalBefore hm hi')] at hcard

private theorem exists_rankPosition_eq {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {a : ℝ≥0} (ha : 0 < a) {k : ℕ} (hk : k < {j | a < m j}.ncard) :
    ∃ i, a < m i ∧ rankPosition m i = k := by
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let S := {j | a < m j}
  have hfin : S.Finite := (finite_le_set hm ha).subset (fun _ h => h.le)
  let _ : Fintype S := hfin.fintype
  let f : S → Fin S.ncard := fun i => ⟨rankPosition m i.1, rankPosition_lt_ncard hm ha i.2⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact rankPosition_inj m hm (x₁ := i.1) (x₂ := j.1) (ha.trans i.2)
      (ha.trans j.2) (congrArg Fin.val hij)
  let e : S ≃ Fin S.ncard := Fintype.equivFinOfCardEq (by simp)
  have hsurj : Function.Surjective (e.symm ∘ f) :=
    Finite.surjective_of_injective (e.symm.injective.comp hf)
  obtain ⟨i, hi⟩ := hsurj (e.symm ⟨k, hk⟩)
  refine ⟨i.1, i.2, ?_⟩
  have hfk : f i = ⟨k, hk⟩ := by simpa using congrArg e hi
  exact congrArg Fin.val hfk

private theorem threshold_nonempty {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    (k : ℕ) : {r | exc m r < (k : ℕ∞) + 1}.Nonempty := by
  have hfin : {i | 1 ≤ m i}.Finite := finite_le_set hm zero_lt_one
  let b := max 1 (sSup (m '' {i | 1 ≤ m i}))
  have hb : ∀ i, m i ≤ b := by
    intro i
    by_cases hi : 1 ≤ m i
    · apply le_trans (le_csSup (hfin.image m).bddAbove ⟨i, hi, rfl⟩)
      exact le_max_right _ _
    · exact (le_of_lt (lt_of_not_ge hi)).trans (le_max_left _ _)
  refine ⟨b + 1, ?_⟩
  have hem : {i | b + 1 < m i} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro i hi
    exact (not_lt_of_ge (hb i))
      ((lt_add_of_pos_right b zero_lt_one).trans (show b + 1 < m i from hi))
  change {i | b + 1 < m i}.encard < (k : ℕ∞) + 1
  rw [hem]
  simp

private theorem lt_rank_iff {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {r : ℝ≥0} (hr : 0 < r) (k : ℕ) :
    r < rank m k ↔ (k : ℕ∞) + 1 ≤ exc m r := by
  constructor
  · intro h
    by_contra hn
    have hlt : exc m r < (k : ℕ∞) + 1 := lt_of_not_ge hn
    exact (not_le_of_gt h) (show rank m k ≤ r from csInf_le' hlt)
  · intro h
    let E := {i | r < m i}
    have hfin : E.Finite := (finite_le_set hm hr).subset (fun _ hi => hi.le)
    have hne : E.Nonempty := by
      rw [← encard_pos]
      exact (show 0 < (k : ℕ∞) + 1 by positivity).trans_le h
    let V := m '' E
    have hVfin : V.Finite := hfin.image m
    have hVne : V.Nonempty := hne.image m
    have hb : sInf V ∈ V := hVne.csInf_mem hVfin
    have hrb : r < sInf V := by
      obtain ⟨i, hi, him⟩ := hb
      rw [← him]
      exact hi
    obtain ⟨t, hrt, htb⟩ := exists_between hrb
    have htE : {i | t < m i} = E := by
      apply Set.Subset.antisymm
      · intro i hi
        exact hrt.trans hi
      · intro i hi
        have hb_le : sInf V ≤ m i := csInf_le (OrderBot.bddBelow V) ⟨i, hi, rfl⟩
        exact htb.trans_le hb_le
    have ht : t ∈ lowerBounds {s | exc m s < (k : ℕ∞) + 1} := by
      intro s hs
      by_contra hst
      have hts : s < t := lt_of_not_ge hst
      have hmono : exc m t ≤ exc m s := encard_mono (fun _ hi => hts.trans hi)
      change {i | t < m i}.encard ≤ exc m s at hmono
      rw [htE] at hmono
      exact (not_le_of_gt hs) (h.trans hmono)
    have hkset : {s | exc m s < (k : ℕ∞) + 1}.Nonempty := threshold_nonempty hm k
    exact hrt.trans_le ((le_csInf_iff' hkset).2 (fun _ hs => ht hs))

private theorem rankPosition_eq_of_rank_pos {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {k : ℕ} (hk : 0 < rank m k) : ∃ i, m i = rank m k ∧ rankPosition m i = k := by
  obtain ⟨r, hr, hrk⟩ := exists_between hk
  have hcard : (k : ℕ∞) + 1 ≤ exc m r := (lt_rank_iff hm hr k).1 hrk
  have hfin : {i | r < m i}.Finite := (finite_le_set hm hr).subset (fun _ hi => hi.le)
  have hkcard : k < {i | r < m i}.ncard := by
    change (k : ℕ∞) + 1 ≤ {i | r < m i}.encard at hcard
    rw [← hfin.cast_ncard_eq] at hcard
    exact_mod_cast (show k + 1 ≤ {i | r < m i}.ncard by exact_mod_cast hcard)
  obtain ⟨i, hri, hpi⟩ := exists_rankPosition_eq hm hr hkcard
  exact ⟨i, (rankPosition_eq_rank hm (hr.trans hri)).symm.trans (by rw [hpi]), hpi⟩

private theorem exc_rank {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {r : ℝ≥0} (hr : 0 < r) : exc (rank m) r = exc m r := by
  have hfin : {i | r < m i}.Finite := (finite_le_set hm hr).subset (fun _ hi => hi.le)
  have hset : {k | r < rank m k} = Iio {i | r < m i}.ncard := by
    ext k
    rw [mem_ofPred_eq, mem_Iio, lt_rank_iff hm hr k]
    change (k : ℕ∞) + 1 ≤ {i | r < m i}.encard ↔ k < {i | r < m i}.ncard
    rw [← hfin.cast_ncard_eq]
    exact_mod_cast Nat.succ_le_iff
  unfold exc
  rw [hset, ← (Set.finite_Iio _).cast_ncard_eq, Set.ncard_Iio_nat]
  exact hfin.cast_ncard_eq

private theorem rank_zero {ι : Type*} (m : ι → ℝ≥0) (k : ℕ)
    (hzero : ∀ i, m i = 0) : rank m k = 0 := by
  unfold rank
  apply bot_unique
  apply csInf_le'
  simp [exc, hzero]

private theorem threshold_nonempty_of_finite_exceed {ι : Type*} (m : ι → ℝ≥0)
    (k : ℕ) {t : ℝ≥0} (ht : exc m t < ⊤) :
    {r | exc m r < (k : ℕ∞) + 1}.Nonempty := by
  have hfin : {i | t < m i}.Finite := Set.encard_lt_top_iff.1 ht
  let b := max t (sSup (m '' {i | t < m i}))
  have hb : ∀ i, m i ≤ b := by
    intro i
    by_cases hi : t < m i
    · exact (le_csSup (hfin.image m).bddAbove ⟨i, hi, rfl⟩).trans (le_max_right _ _)
    · exact (le_of_not_gt hi).trans (le_max_left _ _)
  refine ⟨b + 1, ?_⟩
  have hem : {i | b + 1 < m i} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    intro i hi
    exact (not_lt_of_ge (hb i))
      ((lt_add_of_pos_right b zero_lt_one).trans (show b + 1 < m i from hi))
  change {i | b + 1 < m i}.encard < (k : ℕ∞) + 1
  rw [hem]
  simp

private theorem antitone_rank {ι : Type*} {m : ι → ℝ≥0} : Antitone (rank m) := by
  intro k l hkl
  have hkl' : (k : ℕ∞) + 1 ≤ (l : ℕ∞) + 1 := by
    exact_mod_cast Nat.add_le_add_right hkl 1
  by_cases h : {r | exc m r < (l : ℕ∞) + 1}.Nonempty
  · obtain ⟨t, ht⟩ := h
    have hk : {r | exc m r < (k : ℕ∞) + 1}.Nonempty :=
      threshold_nonempty_of_finite_exceed m k (ht.trans_le le_top)
    apply csInf_le_csInf' hk
    intro r hr
    change exc m r < (k : ℕ∞) + 1 at hr
    change exc m r < (l : ℕ∞) + 1
    exact hr.trans_le hkl' 
  · have hel : {r | exc m r < (l : ℕ∞) + 1} = ∅ :=
      Set.not_nonempty_iff_eq_empty.1 h
    have hek : {r | exc m r < (k : ℕ∞) + 1} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro r hr
      apply h
      refine ⟨r, ?_⟩
      change exc m r < (l : ℕ∞) + 1
      exact hr.trans_le hkl' 
    unfold rank
    rw [hel, hek, NNReal.sInf_empty]

private noncomputable def rankPreimage {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    (q : Function.support (rank m)) : Function.support m :=
  ⟨Classical.choose (rankPosition_eq_of_rank_pos (k := q.1) hm
    (lt_of_le_of_ne bot_le (Ne.symm (show rank m q.1 ≠ (0 : ℝ≥0) from q.2)))), by
    have h := Classical.choose_spec (rankPosition_eq_of_rank_pos (k := q.1) hm
    (lt_of_le_of_ne bot_le (Ne.symm (show rank m q.1 ≠ (0 : ℝ≥0) from q.2))))
    change m (Classical.choose (rankPosition_eq_of_rank_pos (k := q.1) hm
      (lt_of_le_of_ne bot_le (Ne.symm (show rank m q.1 ≠ (0 : ℝ≥0) from q.2))))) ≠ 0
    rw [h.1]
    exact q.2⟩

private theorem rankPreimage_apply {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    (q : Function.support (rank m)) : m (rankPreimage m hm q).1 = rank m q.1 :=
  (Classical.choose_spec (rankPosition_eq_of_rank_pos (k := q.1) hm
    (lt_of_le_of_ne bot_le (Ne.symm (show rank m q.1 ≠ (0 : ℝ≥0) from q.2))))).1

private theorem rankPosition_rankPreimage {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m)
    (q : Function.support (rank m)) : rankPosition m (rankPreimage m hm q).1 = q.1 :=
  (Classical.choose_spec (rankPosition_eq_of_rank_pos (k := q.1) hm
    (lt_of_le_of_ne bot_le (Ne.symm (show rank m q.1 ≠ (0 : ℝ≥0) from q.2))))).2

private theorem rankPreimage_injective {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m) :
    Function.Injective (rankPreimage m hm) := by
  intro q₁ q₂ h
  apply Subtype.ext
  have hi : (rankPreimage m hm q₁).1 = (rankPreimage m hm q₂).1 :=
    congrArg Subtype.val h
  rw [← rankPosition_rankPreimage m hm q₁, ← rankPosition_rankPreimage m hm q₂, hi]

private theorem rankPosition_injective {ι : Type*} (m : ι → ℝ≥0) (hm : Summable m) :
    Function.Injective (fun i : Function.support m => rankPosition m i.1) := by
  intro i j h
  apply Subtype.ext
  have hi : (0 : ℝ≥0) < m i.1 :=
    lt_of_le_of_ne bot_le (Ne.symm (show m i.1 ≠ (0 : ℝ≥0) from i.2))
  have hj : (0 : ℝ≥0) < m j.1 :=
    lt_of_le_of_ne bot_le (Ne.symm (show m j.1 ≠ (0 : ℝ≥0) from j.2))
  exact rankPosition_inj m hm hi hj h

private theorem tsum_coe_rank_eq {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    (∑' k, (rank m k : ℝ≥0∞)) = ∑' i, (m i : ℝ≥0∞) := by
  have hm_support : (∑' i : Function.support m, (m i.1 : ℝ≥0∞)) =
      ∑' i, (m i : ℝ≥0∞) :=
    tsum_subtype_eq_of_support_subset (f := fun i => (m i : ℝ≥0∞))
      (s := Function.support m)
      (fun i hi => by simpa using hi)
  have hr_support : (∑' k : Function.support (rank m), (rank m k.1 : ℝ≥0∞)) =
      ∑' k, (rank m k : ℝ≥0∞) :=
    tsum_subtype_eq_of_support_subset (f := fun k => (rank m k : ℝ≥0∞))
      (s := Function.support (rank m))
      (fun k hk => by simpa using hk)
  apply le_antisymm
  · rw [← hr_support, ← hm_support]
    calc
      (∑' k : Function.support (rank m), (rank m k.1 : ℝ≥0∞)) =
          ∑' k : Function.support (rank m), (m (rankPreimage m hm k).1 : ℝ≥0∞) := by
        apply tsum_congr
        intro k
        exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) (rankPreimage_apply m hm k).symm
      _ ≤ ∑' i : Function.support m, (m i.1 : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective (rankPreimage_injective m hm)
          (fun i : Function.support m => (m i.1 : ℝ≥0∞))
  · rw [← hm_support]
    calc
      (∑' i : Function.support m, (m i.1 : ℝ≥0∞)) =
          ∑' i : Function.support m, (rank m (rankPosition m i.1) : ℝ≥0∞) := by
        apply tsum_congr
        intro i
        exact congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
          (rankPosition_eq_rank hm
            (lt_of_le_of_ne bot_le (Ne.symm (show m i.1 ≠ (0 : ℝ≥0) from i.2)))).symm
      _ ≤ ∑' k, (rank m k : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective
          (g := fun k : ℕ => (rank m k : ℝ≥0∞)) (rankPosition_injective m hm)

private theorem summable_rank {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    Summable (rank m) := by
  apply ENNReal.tsum_coe_ne_top_iff_summable.1
  rw [tsum_coe_rank_eq hm, ← ENNReal.coe_tsum hm]
  exact ENNReal.coe_ne_top

private theorem tsum_rank {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m) :
    ∑' k, rank m k = ∑' i, m i := by
  apply ENNReal.coe_injective
  rw [ENNReal.coe_tsum (summable_rank hm), ENNReal.coe_tsum hm]
  exact tsum_coe_rank_eq hm

private theorem exc_antitone_self {b : ℕ → ℝ≥0} (hb : Antitone b) (k : ℕ) :
    exc b (b k) < (k : ℕ∞) + 1 := by
  have hsub : {j | b k < b j} ⊆ Iio k := by
    intro j hj
    by_contra hjk
    exact (not_lt_of_ge (hb (Nat.le_of_not_gt hjk))) hj
  calc
    exc b (b k) ≤ (Iio k).encard := encard_mono hsub
    _ = k := by rw [← (Set.finite_Iio _).cast_ncard_eq, Set.ncard_Iio_nat]
    _ < (k : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self k

private theorem exc_antitone_of_lt {b : ℕ → ℝ≥0} (hb : Antitone b) {k : ℕ}
    {t : ℝ≥0} (ht : t < b k) : (k : ℕ∞) + 1 ≤ exc b t := by
  have hsub : Iio (k + 1) ⊆ {j | t < b j} := by
    intro j hj
    exact ht.trans_le (hb (Nat.le_of_lt_succ hj))
  calc
    (k : ℕ∞) + 1 = (Iio (k + 1)).encard := by
      rw [← (Set.finite_Iio _).cast_ncard_eq, Set.ncard_Iio_nat]
      norm_num
    _ ≤ exc b t := encard_mono hsub

private theorem rank_eq_of_antitone {ι : Type*} {m : ι → ℝ≥0} (hm : Summable m)
    {b : ℕ → ℝ≥0} (hb : Antitone b)
    (hexc : ∀ {r : ℝ≥0}, 0 < r → exc b r = exc m r) (k : ℕ) : rank m k = b k := by
  apply le_antisymm
  · by_cases hb0 : b k = 0
    · rw [hb0]
      by_contra hrank
      have hrpos : 0 < rank m k := lt_of_not_ge hrank
      obtain ⟨t, ht, htr⟩ := exists_between hrpos
      have hcard : (k : ℕ∞) + 1 ≤ exc b t := hexc ht ▸ (lt_rank_iff hm ht k).1 htr
      have hsub : {j | t < b j} ⊆ Iio k := by
        intro j hj
        by_contra hjk
        have hz : b j = 0 := le_antisymm (hb (Nat.le_of_not_gt hjk) |>.trans_eq hb0) bot_le
        change t < b j at hj
        rw [hz] at hj
        exact (not_lt_of_ge bot_le) hj
      have hle : exc b t ≤ k := by
        calc
          exc b t ≤ (Iio k).encard := encard_mono hsub
          _ = k := by rw [← (Set.finite_Iio _).cast_ncard_eq, Set.ncard_Iio_nat]
      have hk : (k : ℕ∞) < k + 1 := by exact_mod_cast Nat.lt_succ_self k
      exact (not_le_of_gt hk) (hcard.trans hle)
    · apply csInf_le'
      change exc m (b k) < (k : ℕ∞) + 1
      rw [← hexc (lt_of_le_of_ne bot_le (Ne.symm hb0))]
      exact exc_antitone_self hb k
  · apply (le_csInf_iff' (threshold_nonempty hm k)).2
    intro r hr
    by_contra hrb
    obtain ⟨t, hrt, htb⟩ := exists_between (lt_of_not_ge hrb)
    have ht : 0 < t := bot_le.trans_lt hrt
    have hcard : (k : ℕ∞) + 1 ≤ exc m t := hexc ht ▸ exc_antitone_of_lt hb htb
    exact (not_lt_of_ge (csInf_le' hr)) (hrt.trans ((lt_rank_iff hm ht k).2 hcard))

private theorem rank_fin {n : ℕ} (m : Fin n → ℝ≥0) (k : ℕ) :
    rank m k = if hk : k < n then m (Tuple.sort m (Fin.rev ⟨k, hk⟩)) else 0 := by
  let b : ℕ → ℝ≥0 := fun k => if hk : k < n then m (Tuple.sort m (Fin.rev ⟨k, hk⟩)) else 0
  have hb : Antitone b := by
    intro k l hkl
    by_cases hl : l < n
    · have hk : k < n := hkl.trans_lt hl
      simp [b, hk, hl]
      exact Tuple.monotone_sort m (Fin.rev_le_rev.mpr hkl)
    · simp [b, hl]
  have hexc : ∀ {r : ℝ≥0}, 0 < r → exc b r = exc m r := by
    intro r hr
    unfold exc
    apply Set.encard_congr
    let e : {i | r < m i} ≃ {k | r < b k} := {
      toFun i := ⟨(Fin.rev ((Tuple.sort m).symm i.1)).val, by
        have hi : r < m i.1 := i.2
        change r < b (Fin.rev ((Tuple.sort m).symm i.1)).val
        rw [show b (Fin.rev ((Tuple.sort m).symm i.1)).val =
          m i.1 by
          dsimp [b]
          split
          next hk =>
            change m (Tuple.sort m (Fin.rev (Fin.rev ((Tuple.sort m).symm i.1)))) = m i.1
            rw [Fin.rev_rev, Equiv.apply_symm_apply]
          next hk => exact (hk (Fin.rev ((Tuple.sort m).symm i.1)).isLt).elim]
        exact hi⟩
      invFun j :=
        have hjlt : j.1 < n := by
          by_contra h
          have hj : r < b j.1 := j.2
          simp [b, h] at hj
        ⟨Tuple.sort m (Fin.rev ⟨j.1, hjlt⟩), by
          have hj : r < b j.1 := j.2
          simpa [b, hjlt] using hj⟩
      left_inv i := by
        apply Subtype.ext
        change Tuple.sort m (Fin.rev (Fin.rev ((Tuple.sort m).symm i.1))) = i.1
        rw [Fin.rev_rev, Equiv.apply_symm_apply]
      right_inv j := by
        apply Subtype.ext
        let hjlt : j.1 < n := by
          by_contra h
          have hj : r < b j.1 := j.2
          simp [b, h] at hj
        dsimp only
        change (Fin.rev ((Tuple.sort m).symm
          (Tuple.sort m (Fin.rev ⟨j.1, hjlt⟩)))).val = j.1
        rw [Equiv.symm_apply_apply, Fin.rev_rev] }
    exact e.symm
  simpa [b] using rank_eq_of_antitone (Summable.of_finite : Summable m) hb hexc k

end BGW.Probability.MassPartitionRank
