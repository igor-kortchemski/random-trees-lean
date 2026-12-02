/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferCornerAux
import all BGW.Multitype.TwoType.ExceptionalRootTransferPathAux
import Mathlib.Order.LatticeIntervals

/-!
# Shifted corner estimate through the dominant graft

On a fixed box of root summaries with a nonempty graft forest, the black right-corner maximum of
the shifted tree exceeds that of the dominant graft by at most twice the box size. Given the
summary, the dominant graft has the ordinary conditioned law on its count cell. Summing over the
finitely many summaries of the box and adding the tight remainder bounds the shifted probability
by ordinary ones, which tend to zero on any diverging scale.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType

private theorem countCellMax_eq_treeMax {N A : ℕ} (c : CountCell .even N A) :
    countCellBlackRightCornerMax c = treeBlackRightCornerMax c.1.tree :=
  le_antisymm (countCellMax_le c _ fun _ hv => le_treeMax _ hv)
    (treeMax_le _ _ fun _ hv => le_countCellMax c hv)

/-- The box of root summaries used by the tightness hypothesis. -/
private def InBox (C : ℕ) (d : RootGraftData) : Prop :=
  0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
    (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C

private theorem pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self s p a).trans (le_of_eq p.tsum_coe)

private theorem pmf_compl_le {α : Type*} (p : PMF α) (s : Set α) (δ : ℝ≥0∞)
    (h : 1 - δ ≤ p.toOuterMeasure s) : p.toOuterMeasure sᶜ ≤ δ := by
  have hsum : p.toOuterMeasure s + p.toOuterMeasure sᶜ = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    simp_rw [Set.indicator_self_add_compl_apply]
    exact p.tsum_coe
  have hc : p.toOuterMeasure sᶜ = 1 - p.toOuterMeasure s :=
    ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (pmf_toOuterMeasure_le_one p s)) (by rw [add_comm]; exact hsum)
  rw [hc]
  exact (tsub_le_tsub_left h 1).trans (tsub_le_iff_right.mpr le_add_tsub)

private theorem exists_dominantGraftTree {d : RootGraftData} (hb : 0 < d.graftCount) :
    ∃ g, dominantGraftTree d = some g := by
  cases hj : dominantGraft d with
  | none =>
    have := (dominantGraft_eq_none_iff d).mp hj
    simp [RootGraftData.graftCount, this] at hb
  | some k => exact ⟨d.grafts.get k, by simp [dominantGraftTree, hj]⟩

/-- Given a nonempty summary, the dominant graft event has at most the ordinary mass. -/
private theorem summary_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A)
    (a b U V : ℕ) (hb : 0 < b)
    (hcell : 0 < countNormalizer w .even (N - 1 - V) (A - a - U)) (Ev : TwoTypeTree → Prop) :
    (shiftedRootCountLaw w N A h).toOuterMeasure
      {t | rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
        ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} ≤
      (countPMF w .even (N - 1 - V) (A - a - U) hcell).toOuterMeasure {c | Ev c.1} := by
  classical
  set p := shiftedRootCountLaw w N A h with hp
  let F : CountCell .even N A → ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun t =>
    (rootConditioningSummary (rootGraftData t.1.tree), dominantGraftTree (rootGraftData t.1.tree))
  let S : Set (((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree) :=
    {x | x.1 = ((a, b), (U, V)) ∧ ∃ g, x.2 = some g ∧ Ev g}
  have hpre : {t : CountCell .even N A |
      rootConditioningSummary (rootGraftData t.1.tree) = ((a, b), (U, V)) ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g} = F ⁻¹' S := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  let κ : CountCell .even (N - 1 - V) (A - a - U) →
      ((ℕ × ℕ) × (ℕ × ℕ)) × Option TwoTypeTree := fun c => (((a, b), (U, V)), some c.1)
  have hκ : Function.Injective κ := by
    intro c c' hcc
    apply Subtype.ext
    simpa [κ] using hcc
  have hsupp : Function.support (S.indicator (p.map F)) ⊆ Set.range κ := by
    intro x hx
    have hxS : x ∈ S := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    have hxp : x ∈ (p.map F).support := by
      intro h0
      exact hx (by rw [Set.indicator_of_mem hxS]; exact h0)
    obtain ⟨t, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hxp
    obtain ⟨hs, g, hg, -⟩ := hxS
    simp only [F, rootConditioningSummary, Prod.mk.injEq] at hs hg
    obtain ⟨⟨ha, hbb⟩, hUV⟩ := hs
    have hb' : 0 < (rootGraftData t.1.tree).graftCount := by rw [hbb]; exact hb
    have hdc := dominantGraftCounts_eq t hb'
    simp only [hUV] at hdc
    obtain ⟨-, -, hcounts⟩ := hdc
    have hcg : dominantGraftCounts (rootGraftData t.1.tree) = (count g .even, count g .odd) := by
      simp [dominantGraftCounts, hg]
    rw [hcg, ha, Prod.mk.injEq] at hcounts
    have hroot : g.rootType = .even := by
      have hmem : g ∈ (rootGraftData t.1.tree).grafts := by
        simp only [dominantGraftTree, Option.map_eq_some_iff] at hg
        obtain ⟨k, -, rfl⟩ := hg
        exact List.get_mem _ _
      obtain ⟨v, -, hv⟩ := List.mem_flatMap.mp hmem
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
      rfl
    refine ⟨⟨g, hroot, hcounts.1, hcounts.2⟩, ?_⟩
    simp only [κ, F, rootConditioningSummary, ha, hbb, hUV, hg]
  rw [← hκ.tsum_eq hsupp]
  refine ENNReal.tsum_le_tsum fun c => ?_
  by_cases hc : Ev c.1
  · rw [Set.indicator_of_mem (show κ c ∈ S from ⟨rfl, c.1, rfl, hc⟩),
      Set.indicator_of_mem (show c ∈ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]
    by_cases hs0 : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree))
        ((a, b), (U, V)) = 0
    · have hle : (p.map F) (κ c) ≤
          (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) ((a, b), (U, V)) := by
        have hcomp : (p.map fun t => rootConditioningSummary (rootGraftData t.1.tree)) =
            (p.map F).map Prod.fst := by
          rw [PMF.map_comp]
          rfl
        rw [hcomp, PMF.map_apply]
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum (κ c))
        simp [κ]
      rw [hs0] at hle
      exact hle.trans zero_le
    · have := dominantGraft_condLaw w N A a b U V hb h (pos_iff_ne_zero.mpr hs0) hcell c
      calc (p.map F) (κ c) = _ := this
        _ ≤ 1 * countPMF w .even (N - 1 - V) (A - a - U) hcell c :=
          mul_le_mul_left (PMF.coe_le_one _ _) _
        _ = _ := one_mul _
  · rw [Set.indicator_of_notMem (show κ c ∉ S from fun h' => by
        obtain ⟨-, g, hg, hEg⟩ := h'
        simp only [κ, Option.some.injEq] at hg
        exact hc (hg ▸ hEg)),
      Set.indicator_of_notMem (show c ∉ {c : CountCell .even (N - 1 - V) (A - a - U) | Ev c.1}
        from hc)]

/-- Finite-box mixture bound for shifted events controlled by the dominant graft. -/
private theorem shifted_event_le (w : VertexType → ℕ → ℝ≥0) (N A : ℕ)
    (h : 0 < rootCountNormalizer
      (Function.update w .even (degreeShift (w .even))) w .even N A) (C : ℕ)
    (hcell : ∀ a U V : Fin (C + 1),
      0 < countNormalizer w .even (N - 1 - (V : ℕ)) (A - (a : ℕ) - (U : ℕ)))
    (E : CountCell .even N A → Prop) (Ev : TwoTypeTree → Prop)
    (hE : ∀ t, InBox C (rootGraftData t.1.tree) → E t →
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g) :
    (shiftedRootCountLaw w N A h).toOuterMeasure {t | E t} ≤
      (shiftedRootDataLaw w N A h).toOuterMeasure {d | ¬ InBox C d} +
        ∑ x : Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1),
          (countPMF w .even (N - 1 - (x.2.2.2 : ℕ)) (A - (x.1 : ℕ) - (x.2.2.1 : ℕ))
            (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure {c | Ev c.1} := by
  classical
  let G : Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1) → Set (CountCell .even N A) :=
    fun x => {t | rootConditioningSummary (rootGraftData t.1.tree) =
      (((x.1 : ℕ), (x.2.1 : ℕ)), ((x.2.2.1 : ℕ), (x.2.2.2 : ℕ))) ∧
      ∃ g, dominantGraftTree (rootGraftData t.1.tree) = some g ∧ Ev g}
  have hcover : {t | E t} ⊆ {t : CountCell .even N A | ¬ InBox C (rootGraftData t.1.tree)} ∪
      ⋃ x ∈ (Finset.univ : Finset (Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1))),
        G x := by
    intro t ht
    by_cases hbox : InBox C (rootGraftData t.1.tree)
    · right
      obtain ⟨hb, ha, hbC, hU, hV⟩ := hbox
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
      refine ⟨(⟨_, Nat.lt_succ_of_le ha⟩, ⟨_, Nat.lt_succ_of_le hbC⟩,
        ⟨_, Nat.lt_succ_of_le hU⟩, ⟨_, Nat.lt_succ_of_le hV⟩), rfl,
        hE t ⟨hb, ha, hbC, hU, hV⟩ ht⟩
    · exact Or.inl hbox
  refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
  gcongr
  · rw [shiftedRootDataLaw, PMF.toOuterMeasure_map_apply]
    rfl
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rcases Nat.eq_zero_or_pos (x.2.1 : ℕ) with hb0 | hb
    · have hempty : G x = ∅ := by
        ext t
        simp only [G, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hs
        simp only [rootConditioningSummary, Prod.mk.injEq] at hs
        have hg : (rootGraftData t.1.tree).grafts = [] := by
          rw [← List.length_eq_zero_iff]
          exact hs.1.2.trans hb0
        have hnone : dominantGraft (rootGraftData t.1.tree) = none :=
          (dominantGraft_eq_none_iff _).mpr hg
        simp [dominantGraftTree, hnone]
      rw [hempty, measure_empty]
      exact zero_le
    · exact summary_event_le w N A h x.1 x.2.1 x.2.2.1 x.2.2.2 hb _ Ev

/-- Shifted-law estimate for the maximum of the actual black corners on `Fin (N n)`.
Each fixed box has a common positive tail for the ordinary corner estimates. Any diverging
scale absorbs the bounded deterministic graft error; the source takes the scale to be its size
parameter. -/
theorem shifted_blackRightCornerMax_div_tendsto
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ)
    (h : ∀ n, 0 < rootCountNormalizer
      (Function.update (w n) .even (degreeShift (w n .even)))
        (w n) .even (N n) (A n))
    (scale : ℕ → ℝ) (hscale : Tendsto scale atTop atTop)
    (hordinary : ∀ C : ℕ, ∃ n₀ : ℕ, ∃ hc : ∀ (n : Set.Ici n₀) (a U V : ℕ),
      a ≤ C → U ≤ C → V ≤ C →
        0 < countNormalizer (w n) .even (N n - 1 - V) (A n - a - U),
      ∀ (a U V : ℕ) (ha : a ≤ C) (hU : U ≤ C) (hV : V ≤ C),
        ∀ δ : ℝ, 0 < δ → Tendsto (fun n : Set.Ici n₀ =>
          (PMF.toOuterMeasure
            (countPMF (w n) .even (N n - 1 - V) (A n - a - U) (hc n a U V ha hU hV))
            {s | δ ≤ (countCellBlackRightCornerMax s : ℝ) / scale n}).toReal)
          atTop (𝓝 0))
    (htight : ∀ δ : ℝ, 0 < δ → ∃ C : ℕ, ∀ᶠ n in atTop,
      1 - ENNReal.ofReal δ ≤ (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
        {d | 0 < d.graftCount ∧ d.whiteDegree ≤ C ∧ d.graftCount ≤ C ∧
          (nonDominantCounts d).1 ≤ C ∧ (nonDominantCounts d).2 ≤ C})
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) / scale n}).toReal) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨C, hC⟩ := htight (η / 4) (by positivity)
  obtain ⟨n₀, hc, hlim⟩ := hordinary C
  let X := Fin (C + 1) × Fin (C + 1) × Fin (C + 1) × Fin (C + 1)
  let K : ℕ := (Finset.univ : Finset X).card
  have hK : 0 < K := Finset.card_pos.mpr Finset.univ_nonempty
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hev : ∀ᶠ m : Set.Ici n₀ in atTop, ∀ x : X,
      (PMF.toOuterMeasure (countPMF (w m) .even (N m - 1 - (x.2.2.2 : ℕ))
        (A m - (x.1 : ℕ) - (x.2.2.1 : ℕ))
        (hc m x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2) (Nat.lt_succ_iff.mp x.2.2.1.2)
          (Nat.lt_succ_iff.mp x.2.2.2.2)))
        {s | ε / 2 ≤ (countCellBlackRightCornerMax s : ℝ) / scale m}).toReal <
        η / (4 * K) := by
    rw [Filter.eventually_all]
    intro x
    exact (hlim x.1 x.2.2.1 x.2.2.2 (Nat.lt_succ_iff.mp x.1.2) (Nat.lt_succ_iff.mp x.2.2.1.2)
      (Nat.lt_succ_iff.mp x.2.2.2.2) (ε / 2) (by positivity)).eventually
      (gt_mem_nhds (by positivity))
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp (hC.and
    ((hscale.eventually_ge_atTop (4 * C / ε + 1))))
  refine ⟨max n₁ m₁.1, fun n hn => ?_⟩
  have hn₀ : n₀ ≤ n := le_trans m₁.2 (le_trans (le_max_right _ _) hn)
  let m : Set.Ici n₀ := ⟨n, hn₀⟩
  have hm : m₁ ≤ m := show (m₁ : ℕ) ≤ n from le_trans (le_max_right _ _) hn
  obtain ⟨htn, hsn⟩ := hn₁ n (le_trans (le_max_left _ _) hn)
  have hspos : 0 < scale n := by
    have : 0 ≤ 4 * (C : ℝ) / ε := by positivity
    linarith
  have hcell : ∀ a U V : Fin (C + 1),
      0 < countNormalizer (w n) .even (N n - 1 - (V : ℕ)) (A n - (a : ℕ) - (U : ℕ)) :=
    fun a U V => hc m a U V (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp U.2)
      (Nat.lt_succ_iff.mp V.2)
  have hmix := shifted_event_le (w n) (N n) (A n) (h n) C hcell
    (fun s => ε ≤ (countCellBlackRightCornerMax s : ℝ) / scale n)
    (fun g => ε / 2 ≤ (treeBlackRightCornerMax g.tree : ℝ) / scale n)
    (by
      intro t hbox ht
      obtain ⟨g, hg⟩ := exists_dominantGraftTree hbox.1
      refine ⟨g, hg, ?_⟩
      obtain ⟨-, hhi⟩ := dominantGraft_corner_le t
      have hdom : dominantBlackRightCornerMax (rootGraftData t.1.tree) =
          treeBlackRightCornerMax g.tree := by
        simp [dominantBlackRightCornerMax, dominantGraftTreeOrLeaf, hg]
      rw [hdom] at hhi
      have hhiR : (countCellBlackRightCornerMax t : ℝ) ≤
          treeBlackRightCornerMax g.tree + (2 * C : ℝ) := by
        have h2 : (rootGraftData t.1.tree).whiteDegree + (nonDominantCounts
            (rootGraftData t.1.tree)).1 ≤ 2 * C := by
          have := hbox.2.1
          have := hbox.2.2.2.1
          omega
        have : (countCellBlackRightCornerMax t : ℝ) ≤
            ((treeBlackRightCornerMax g.tree + 2 * C : ℕ) : ℝ) := by
          exact_mod_cast hhi.trans (by omega)
        push_cast at this
        exact this
      have ht' : ε * scale n ≤ countCellBlackRightCornerMax t := by
        have := ht
        rwa [le_div_iff₀ hspos] at this
      rw [le_div_iff₀ hspos]
      have hCs : 2 * (C : ℝ) ≤ ε / 2 * scale n := by
        have h4 : 4 * (C : ℝ) / ε ≤ scale n := by linarith
        rw [div_le_iff₀ hε] at h4
        nlinarith
      nlinarith)
  have hbox : (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {d | ¬ InBox C d} ≤ ENNReal.ofReal (η / 4) := by
    have := pmf_compl_le _ _ _ htn
    exact this
  have hterm : ∀ x : X, ((countPMF (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
      (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure
        {c | ε / 2 ≤ (treeBlackRightCornerMax c.1.tree : ℝ) / scale n}).toReal ≤
      η / (4 * K) := by
    intro x
    have h1 := hm₁ m hm x
    have hset : {c : CountCell .even (N n - 1 - (x.2.2.2 : ℕ)) (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) |
        ε / 2 ≤ (treeBlackRightCornerMax c.1.tree : ℝ) / scale n} =
        {s | ε / 2 ≤ (countCellBlackRightCornerMax s : ℝ) / scale n} := by
      ext c
      simp only [Set.mem_ofPred_eq, countCellMax_eq_treeMax]
    rw [hset]
    exact h1.le
  -- assemble in real numbers
  have hfin : ∀ x : X, (countPMF (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
      (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure
        {c | ε / 2 ≤ (treeBlackRightCornerMax c.1.tree : ℝ) / scale n} ≠ ⊤ :=
    fun x => ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
  have hboxfin : (shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {d | ¬ InBox C d} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hboxfin,
    (ENNReal.sum_ne_top.mpr fun x _ => hfin x)⟩) hmix
  rw [ENNReal.toReal_add hboxfin (ENNReal.sum_ne_top.mpr fun x _ => hfin x),
    ENNReal.toReal_sum fun x _ => hfin x] at hreal
  have h1 : ((shiftedRootDataLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {d | ¬ InBox C d}).toReal ≤ η / 4 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbox
  have h2 : ∑ x : X, ((countPMF (w n) .even (N n - 1 - (x.2.2.2 : ℕ))
      (A n - (x.1 : ℕ) - (x.2.2.1 : ℕ)) (hcell x.1 x.2.2.1 x.2.2.2)).toOuterMeasure
        {c | ε / 2 ≤ (treeBlackRightCornerMax c.1.tree : ℝ) / scale n}).toReal ≤ η / 4 := by
    refine (Finset.sum_le_sum fun x _ => hterm x).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    show (K : ℝ) * (η / (4 * K)) = η / 4
    field_simp
  have hnn : 0 ≤ ((shiftedRootCountLaw (w n) (N n) (A n) (h n)).toOuterMeasure
      {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) / scale n}).toReal := ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end BGW.Multitype.TwoType
