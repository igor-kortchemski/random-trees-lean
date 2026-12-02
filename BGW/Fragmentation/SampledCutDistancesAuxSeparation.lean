/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.Skeleton
public import BGW.Fragmentation.SampledCutDistancesAuxCore
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Private measurable-separation calculus for coherent component families.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BGW.Fragmentation.SampledCutSeparation

/-- First unequal-component time for a generic component family. -/
private def first {X Ω : Type*}
    (C : Ω → ℝ → X → Set X) (V W : Ω → X) (ω : Ω) : ℝ≥0∞ :=
  sInf (ENNReal.ofReal ''
    {s | 0 ≤ s ∧ C ω s (V ω) ≠ C ω s (W ω)})

private def Separated {X Ω : Type*} (C : Ω → ℝ → X → Set X) (V W : Ω → X)
    (ω : Ω) : Prop :=
  {s | 0 ≤ s ∧ C ω s (V ω) ≠ C ω s (W ω)}.Nonempty

private lemma first_ne_top_iff {X Ω : Type*} (C : Ω → ℝ → X → Set X) (V W : Ω → X)
    (ω : Ω) :
    first C V W ω ≠ ⊤ ↔ Separated C V W ω := by
  constructor
  · intro h
    by_contra hn
    have he : {s | 0 ≤ s ∧ C ω s (V ω) ≠ C ω s (W ω)} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hn
    simp [first, he] at h
  · rintro ⟨s, hs⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le ⟨s, hs, rfl⟩)

private lemma eq_of_lt_first {X Ω : Type*} (C : Ω → ℝ → X → Set X) (V W : Ω → X)
    (ω : Ω) {s : ℝ} (hs : 0 ≤ s) (hlt : ENNReal.ofReal s < first C V W ω) :
    C ω s (V ω) = C ω s (W ω) := by
  by_contra hne
  have hle : first C V W ω ≤ ENNReal.ofReal s := sInf_le ⟨s, ⟨hs, hne⟩, rfl⟩
  exact (not_lt_of_ge hle) hlt

/-- Measurable first separation for coherent full components. -/
private theorem measurable_first {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [TopologicalSpace X] (P : Ω → ℝ → Set X) (V W : Ω → X)
    (hV : Measurable V) (hW : Measurable W)
    (hP : ∀ ω, MonotoneOn (P ω) (Set.Ici 0))
    (hC : MeasurableSet {q : (Ω × ℝ × X) × X |
      q.2 ∈ connectedComponentIn (P q.1.1 q.1.2.1)ᶜ q.1.2.2}) :
    Measurable fun ω => first (fun ω s x => connectedComponentIn (P ω s)ᶜ x) V W ω := by
  let C : Ω → ℝ → X → Set X := fun ω s x => connectedComponentIn (P ω s)ᶜ x
  have hempty : ∀ ω s x, x ∉ C ω s x → C ω s x = ∅ := by
    intro ω s x hx
    apply connectedComponentIn_eq_empty
    intro hxs
    exact hx (mem_connectedComponentIn hxs)

  classical
  have hconst : ∀ p : Prop, MeasurableSet {ω : Ω | p} := by
    intro p
    by_cases hp : p <;> simp
  let self : Ω → ℝ → X → Prop := fun ω s x => x ∈ C ω s x
  let common : Ω → ℝ → Prop := fun ω s =>
    self ω s (V ω) ∧ self ω s (W ω) ∧ W ω ∈ C ω s (V ω)
  let bothEmpty : Ω → ℝ → Prop := fun ω s =>
    ¬ self ω s (V ω) ∧ ¬ self ω s (W ω)
  let loss : Ω → Set ℝ := fun ω => {s | 0 ≤ s ∧ ¬ common ω s}
  let d : Ω → ℝ≥0∞ := fun ω => sInf (ENNReal.ofReal '' loss ω)
  have hselfmeas : ∀ (F : Ω → X), Measurable F →
      MeasurableSet {q : Ω × ℝ | self q.1 q.2 (F q.1)} := by
    intro F hF
    change MeasurableSet ((fun q : Ω × ℝ => ((q.1, q.2, F q.1), F q.1)) ⁻¹'
      {q : (Ω × ℝ × X) × X | q.2 ∈ C q.1.1 q.1.2.1 q.1.2.2})
    apply hC.preimage
    exact (measurable_fst.prodMk (measurable_snd.prodMk (hF.comp measurable_fst))).prodMk
      (hF.comp measurable_fst)
  have hWV : MeasurableSet {q : Ω × ℝ | W q.1 ∈ C q.1 q.2 (V q.1)} := by
    change MeasurableSet ((fun q : Ω × ℝ => ((q.1, q.2, V q.1), W q.1)) ⁻¹'
      {q : (Ω × ℝ × X) × X | q.2 ∈ C q.1.1 q.1.2.1 q.1.2.2})
    apply hC.preimage
    exact (measurable_fst.prodMk (measurable_snd.prodMk (hV.comp measurable_fst))).prodMk
      (hW.comp measurable_fst)
  have hcommon : MeasurableSet {q : Ω × ℝ | common q.1 q.2} :=
    (hselfmeas V hV).inter ((hselfmeas W hW).inter hWV)
  have hboth : MeasurableSet {q : Ω × ℝ | bothEmpty q.1 q.2} :=
    (hselfmeas V hV).compl.inter (hselfmeas W hW).compl
  have hcomm_iff : ∀ ω s, common ω s ↔
      C ω s (V ω) = C ω s (W ω) ∧ ¬ bothEmpty ω s := by
    intro ω s
    constructor
    · rintro ⟨hV0, hW0, hmem⟩
      have heq : C ω s (W ω) = C ω s (V ω) :=
        (connectedComponentIn_eq (x := V ω) (y := W ω) hmem).symm
      exact ⟨heq.symm, fun hb => hb.1 hV0⟩
    · rintro ⟨heq, hb⟩
      have hm : W ω ∈ C ω s (V ω) := by
        by_contra hn
        have hln : ¬ self ω s (V ω) := by
          intro hV0
          have hnon : (C ω s (V ω)).Nonempty := ⟨V ω, hV0⟩
          have hnonW : (C ω s (W ω)).Nonempty := heq ▸ hnon
          exact hn (heq.symm ▸
            mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp hnonW))
        have hrn : ¬ self ω s (W ω) := fun hW0 => hn (by simpa [heq] using hW0)
        exact hb ⟨hln, hrn⟩
      have hV0 : self ω s (V ω) := mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.mp ⟨W ω, hm⟩)
      have hnW : (C ω s (W ω)).Nonempty := heq ▸ (⟨W ω, hm⟩ :
        (C ω s (V ω)).Nonempty)
      have hW0 : self ω s (W ω) := mem_connectedComponentIn
        (connectedComponentIn_nonempty_iff.mp hnW)
      exact ⟨hV0, hW0, hm⟩
  have hCommon_mono : ∀ ω s t, 0 ≤ s → s ≤ t → common ω t → common ω s := by
    intro ω s t hs hst hcom
    have hmono := Set.compl_subset_compl.mpr (hP ω hs (hs.trans hst) hst)
    exact ⟨connectedComponentIn_mono _ hmono hcom.1,
      connectedComponentIn_mono _ hmono hcom.2.1,
      connectedComponentIn_mono _ hmono hcom.2.2⟩
  have hne_notcommon : ∀ ω s, C ω s (V ω) ≠ C ω s (W ω) → ¬ common ω s := by
    intro ω s hne hc
    exact hne ((hcomm_iff ω s).1 hc).1
  have hne_live : ∀ ω s, C ω s (V ω) ≠ C ω s (W ω) → ¬ bothEmpty ω s := by
    intro ω s hne hb
    exact hne (by rw [hempty _ _ _ hb.1, hempty _ _ _ hb.2])
  have hd_le : ∀ ω, d ω ≤ first C V W ω := by
    intro ω
    apply le_sInf
    rintro _ ⟨s, hs, rfl⟩
    exact sInf_le ⟨s, ⟨hs.1, hne_notcommon ω s hs.2⟩, rfl⟩
  have hD_of_lt : ∀ ω s, 0 ≤ s → d ω < ENNReal.ofReal s → ¬ common ω s := by
    intro ω s hs hd
    obtain ⟨a, ha, hts⟩ := sInf_lt_iff.1 hd
    obtain ⟨t, ht, rfl⟩ := ha
    have htr : t < s := by
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1).1 hts
    exact fun hc => ht.2 (hCommon_mono ω t s ht.1 htr.le hc)
  have hfirst_eq : ∀ ω, Separated C V W ω →
      first C V W ω = d ω := by
    intro ω hsep
    apply le_antisymm ?_ (hd_le ω)
    by_contra hnot
    have hdt : d ω < first C V W ω := lt_of_not_ge hnot
    obtain ⟨t, ht⟩ := hsep
    have hτt : first C V W ω ≤ ENNReal.ofReal t :=
      sInf_le ⟨t, ht, rfl⟩
    have hdτ : d ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdt.trans_le hτt).le
    have hτ : first C V W ω ≠ ⊤ :=
      (first_ne_top_iff C V W ω).2 ⟨t, ht⟩
    obtain ⟨r, hdr, hrτ, hrt⟩ : ∃ r : ℝ, d ω < ENNReal.ofReal r ∧
        r < (first C V W ω).toReal ∧ r < t := by
      have hmin : (d ω).toReal < min ((first C V W ω).toReal) t := by
        rw [lt_min_iff]
        exact ⟨(ENNReal.lt_ofReal_iff_toReal_lt hdτ).1 (by
          rwa [ENNReal.ofReal_toReal hτ]), ENNReal.toReal_lt_of_lt_ofReal (hdt.trans_le hτt)⟩
      obtain ⟨r, hdr, hrt⟩ := exists_between hmin
      exact ⟨r, (ENNReal.lt_ofReal_iff_toReal_lt hdτ).2 hdr,
        (lt_min_iff.1 hrt).1, (lt_min_iff.1 hrt).2⟩
    have hr0 : 0 ≤ r := by
      have hd0 : 0 ≤ (d ω).toReal := ENNReal.toReal_nonneg
      have hdrl : (d ω).toReal < r := (ENNReal.lt_ofReal_iff_toReal_lt hdτ).1 hdr
      exact hd0.trans hdrl.le
    have hnc := hD_of_lt ω r hr0 hdr
    have heq : C ω r (V ω) = C ω r (W ω) :=
      eq_of_lt_first C V W ω hr0 ((ENNReal.ofReal_lt_iff_lt_toReal hr0 hτ).2 hrτ)
    have hboth : bothEmpty ω r := by
      by_contra hb
      exact hnc ((hcomm_iff ω r).2 ⟨heq, hb⟩)
    have hsub' : ∀ x, C ω t x ⊆ C ω r x := fun x =>
      connectedComponentIn_mono x (Set.compl_subset_compl.mpr
        (hP ω hr0 (hr0.trans hrt.le) hrt.le))
    have hself : self ω t (V ω) ∨ self ω t (W ω) := by
      by_contra hn
      exact hne_live ω t ht.2 ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
    have hselfr : self ω r (V ω) ∨ self ω r (W ω) := by
      rcases hself with hV0 | hW0
      · exact Or.inl (hsub' _ hV0)
      · exact Or.inr (hsub' _ hW0)
    exact hselfr.elim (fun h => hboth.1 h) (fun h => hboth.2 h)
  have hdmeas : Measurable d := by
    apply measurable_of_Iio
    intro q
    have heq : d ⁻¹' Set.Iio q = ⋃ r : ℚ, {ω | 0 ≤ (r : ℝ) ∧
        ENNReal.ofReal (r : ℝ) < q ∧ ¬ common ω (r : ℝ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hd
        change sInf (ENNReal.ofReal '' loss ω) < q at hd
        obtain ⟨a, ha, htq⟩ := sInf_lt_iff.1 hd
        obtain ⟨t, ht, rfl⟩ := ha
        have ht0 : 0 ≤ t := ht.1
        by_cases hq : q = ⊤
        · obtain ⟨r, htr, _hr⟩ := exists_rat_btwn (show t < t + 1 by linarith)
          refine ⟨r, (ht0.trans htr.le), by simp [hq], ?_⟩
          have hdrl : d ω < ENNReal.ofReal (r : ℝ) := lt_of_le_of_lt
            (show d ω ≤ ENNReal.ofReal t from sInf_le ⟨t, ht, rfl⟩)
            ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).2 htr)
          exact hD_of_lt ω (r : ℝ) (ht0.trans htr.le) hdrl
        · have htq' : t < q.toReal := by
            simpa [ENNReal.toReal_ofReal ht0] using
              (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hq).2 htq
          obtain ⟨r, htr, hrq⟩ := exists_rat_btwn htq'
          have hr0 : 0 ≤ (r : ℝ) := ht0.trans htr.le
          have hdq : d ω < ENNReal.ofReal (r : ℝ) :=
            (sInf_lt_iff).2 ⟨ENNReal.ofReal t, ⟨t, ht, rfl⟩,
              (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0).2 htr⟩
          exact ⟨r, hr0, (ENNReal.ofReal_lt_iff_lt_toReal hr0 hq).2 hrq,
            hD_of_lt ω r hr0 hdq⟩
      · rintro ⟨r, hr0, hrq, hnc⟩
        exact (show d ω ≤ ENNReal.ofReal (r : ℝ) from
          sInf_le ⟨r, ⟨hr0, hnc⟩, rfl⟩).trans_lt hrq
    rw [heq]
    apply MeasurableSet.iUnion
    intro r
    have ht : MeasurableSet {ω | ENNReal.ofReal (r : ℝ) < q ∧ ¬ common ω (r : ℝ)} := by
      simpa only [Set.preimage, Set.inter_def, Set.mem_ofPred_eq, Set.mem_compl_iff, id_eq] using
        ((measurableSet_lt measurable_const measurable_const).inter
          (hcommon.compl.preimage
            (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (r : ℝ)))))
    exact (hconst (0 ≤ (r : ℝ))).inter ht
  have hdtime : Measurable fun ω => (d ω).toReal := hdmeas.ennreal_toReal
  have hA1 : MeasurableSet {ω | ∃ r : ℚ, 0 ≤ (r : ℝ) ∧
      d ω < ENNReal.ofReal (r : ℝ) ∧
      ¬ common ω (r : ℝ) ∧ ¬ bothEmpty ω (r : ℝ)} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun r =>
      (hconst (0 ≤ (r : ℝ))).inter ((measurableSet_lt hdmeas measurable_const).inter
        ((hcommon.compl.preimage
          (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (r : ℝ)))).inter
        (hboth.compl.preimage
          (measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => (r : ℝ))))))
  have hEqAt : MeasurableSet {ω | C ω (d ω).toReal (V ω) ≠ C ω (d ω).toReal (W ω)} := by
    have heq : {ω | C ω (d ω).toReal (V ω) = C ω (d ω).toReal (W ω)} =
        {ω | bothEmpty ω (d ω).toReal ∨ W ω ∈ C ω (d ω).toReal (V ω)} := by
      ext ω
      constructor
      · intro heq
        by_cases hb : bothEmpty ω (d ω).toReal
        · exact Or.inl hb
        · exact Or.inr (by
            have hc := (hcomm_iff ω (d ω).toReal).2 ⟨heq, hb⟩
            exact hc.2.2)
      · rintro (hb | hm)
        · change C ω (d ω).toReal (V ω) = C ω (d ω).toReal (W ω)
          rw [hempty _ _ _ hb.1, hempty _ _ _ hb.2]
        · exact connectedComponentIn_eq (x := V ω) (y := W ω) hm
    change MeasurableSet ({ω | C ω (d ω).toReal (V ω) = C ω (d ω).toReal (W ω)}ᶜ)
    rw [heq]
    exact ((hboth.preimage (measurable_id.prodMk hdtime)).union
      (hWV.preimage (measurable_id.prodMk hdtime))).compl
  have hval : ∀ ω, first C V W ω = if
      C ω (d ω).toReal (V ω) ≠ C ω (d ω).toReal (W ω) ∨
        ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ d ω < ENNReal.ofReal (r : ℝ) ∧
          ¬ common ω (r : ℝ) ∧ ¬ bothEmpty ω (r : ℝ) then d ω else ⊤ := by
    intro ω
    by_cases hsep : Separated C V W ω
    · obtain ⟨t, ht⟩ := hsep
      have hfd := hfirst_eq ω ⟨t, ht⟩
      have hdτ : d ω ≠ ⊤ := hfd ▸ (first_ne_top_iff C V W ω).2 ⟨t, ht⟩
      have hLE : d ω ≤ ENNReal.ofReal t := hfd ▸ sInf_le ⟨t, ht, rfl⟩
      have hcondition : C ω (d ω).toReal (V ω) ≠ C ω (d ω).toReal (W ω) ∨
          ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ d ω < ENNReal.ofReal (r : ℝ) ∧
            ¬ common ω (r : ℝ) ∧ ¬ bothEmpty ω (r : ℝ) := by
        by_cases heq : t = (d ω).toReal
        · subst t
          exact Or.inl ht.2
        · have hlt : (d ω).toReal < t := by
            have hle : (d ω).toReal ≤ t := by
              rw [← ENNReal.toReal_ofReal ht.1]
              exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hLE
            exact lt_of_le_of_ne hle (Ne.symm heq)
          obtain ⟨r, hdr, hrt⟩ := exists_rat_btwn hlt
          have hr0 : 0 ≤ (r : ℝ) := ENNReal.toReal_nonneg.trans hdr.le
          have hdrl : d ω < ENNReal.ofReal (r : ℝ) :=
            (ENNReal.lt_ofReal_iff_toReal_lt hdτ).2 hdr
          right
          refine ⟨r, hr0, hdrl, hD_of_lt ω r hr0 hdrl, fun hb => ?_⟩
          have hsub' : ∀ x, C ω t x ⊆ C ω (r : ℝ) x := fun x =>
            connectedComponentIn_mono x (Set.compl_subset_compl.mpr
              (hP ω hr0 (hr0.trans hrt.le) hrt.le))
          have hlive : self ω t (V ω) ∨ self ω t (W ω) := by
            by_contra hn
            exact hne_live ω t ht.2 ⟨fun h => hn (Or.inl h), fun h => hn (Or.inr h)⟩
          have hselfr : self ω (r : ℝ) (V ω) ∨ self ω (r : ℝ) (W ω) := by
            rcases hlive with hV0 | hW0
            · exact Or.inl (hsub' _ hV0)
            · exact Or.inr (hsub' _ hW0)
          exact hselfr.elim (fun h => hb.1 h) (fun h => hb.2 h)
      simp only [hcondition, ite_true]
      exact hfd
    · have hcondition : ¬ (C ω (d ω).toReal (V ω) ≠ C ω (d ω).toReal (W ω) ∨
          ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ d ω < ENNReal.ofReal (r : ℝ) ∧
            ¬ common ω (r : ℝ) ∧ ¬ bothEmpty ω (r : ℝ)) := by
        intro hc
        rcases hc with hne | ⟨r, hr0, _, hnc, hb⟩
        · exact hsep ⟨(d ω).toReal, ENNReal.toReal_nonneg, hne⟩
        · apply hsep
          refine ⟨(r : ℝ), hr0, ?_⟩
          exact fun heq => hnc ((hcomm_iff ω (r : ℝ)).2 ⟨heq, hb⟩)
      have htop : first C V W ω = ⊤ := by
        by_contra hne
        exact hsep ((first_ne_top_iff C V W ω).1 hne)
      simp only [hcondition, ite_false]
      exact htop
  change Measurable fun ω => first C V W ω
  simp_rw [hval]
  exact Measurable.ite (hEqAt.union hA1) hdmeas measurable_const

end BGW.Fragmentation.SampledCutSeparation

namespace BGW.Fragmentation

section Measurability

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable [TopologicalSpace X]

/-- First separation is measurable on coherent rains with jointly measurable component
membership. Rational tests find first loss of a common live component. An endpoint test
distinguishes a singleton separation time from two simultaneous deletions.
[KortchemskiThevenin2023]:367,371. -/
theorem measurable_firstSeparation (P : Ω → ℝ → Set X) (V W : Ω → X)
    (hP : ∀ ω, MonotoneOn (P ω) (Set.Ici 0)) (hV : Measurable V) (hW : Measurable W)
    (hC : MeasurableSet {q : (Ω × ℝ × X) × X |
      q.2 ∈ fullComponent (P q.1.1) q.1.2.1 q.1.2.2}) :
    Measurable fun ω => firstSeparation (P ω) (V ω) (W ω) := by
  apply SampledCutSeparation.measurable_first P V W hV hW hP
  exact hC

end Measurability

end BGW.Fragmentation
