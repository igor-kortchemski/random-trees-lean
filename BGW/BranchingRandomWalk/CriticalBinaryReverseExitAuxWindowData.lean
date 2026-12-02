/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryReverseExitAuxSeries

/-!
# Critical binary reverse-window data

Stopped marks, assembly, and measurability of the parameterized product measure.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Classical

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-- The reproduction stored at a stopped generation and its observation bit. -/
private abbrev CriticalReverseWindowObservedReproduction := Reproduction × Bool

/-- Product-coded stopped spine data used by the fixed-window kernels. -/
private abbrev CriticalReverseWindowStoppedData :=
  ℕ × (ℕ → ℕ) × (ℕ → CriticalReverseWindowObservedReproduction)

/-- Encode a stopped reproduction observation without losing its activity bit. -/
private abbrev criticalEncodeObservedReproduction (r : CriticalObservedReproduction) :
    CriticalReverseWindowObservedReproduction :=
  match r with
  | Sum.inl value => (value, true)
  | Sum.inr () => ((0, fun _ => 0), false)

/-- Encode the stopped data while preserving time, directions and observed litters. -/
private abbrev criticalEncodeStoppedSpineData (d : CriticalStoppedSpineData) :
    CriticalReverseWindowStoppedData :=
  (d.1, d.2.1, fun k => criticalEncodeObservedReproduction (d.2.2 k))

/-- Stopped marks, original descendant fields and absolute sibling starts. -/
private abbrev CriticalReverseWindowData :=
  CriticalReverseWindowStoppedData ×
    (((ℕ × ℕ) → ReproductionField) × ((ℕ × ℕ) → ℝ))

/-- Extract stopped marks, original fields and absolute starts for every sibling index. -/
private abbrev criticalReverseWindowData (L x : ℝ) (m : CriticalMarkedField) :
    CriticalReverseWindowData :=
  (criticalEncodeStoppedSpineData (criticalStoppedSpineData L x m),
    (criticalOffSpineFields L x m, fun kj => criticalOffSpineStart x m kj))

/-- The retained data extraction is measurable. -/
private theorem measurable_criticalReverseWindowData (L x : ℝ) :
    Measurable (criticalReverseWindowData L x) := by
  have henc : Measurable criticalEncodeObservedReproduction := by
    apply measurable_fun_sum
    · exact measurable_id.prodMk measurable_const
    · exact measurable_const.prodMk measurable_const
  have hencdata : Measurable criticalEncodeStoppedSpineData := by
    apply Measurable.prodMk measurable_fst
    apply Measurable.prodMk (measurable_fst.comp measurable_snd)
    apply Measurable.of_eval
    intro k
    exact henc.comp ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hstarts : Measurable (fun m : CriticalMarkedField =>
      fun kj => criticalOffSpineStart x m kj) := by
    apply Measurable.of_eval
    intro kj
    rw [show (fun m : CriticalMarkedField => criticalOffSpineStart x m kj) =
        (fun m => criticalMarkedPosition x m kj.1 +
          (m.1 (criticalSpineAddress m.2 kj.1)).2 (kj.2 - 1)) by
      funext m
      exact binaryReverseExit_position_append_singleton x m.1
        (criticalSpineAddress m.2 kj.1) kj.2]
    exact (binaryReverseExit_measurable_markedPosition x kj.1).add
      ((measurable_pi_apply (kj.2 - 1)).comp (measurable_snd.comp (by
        simpa using binaryReverseExit_measurable_spineField ([] : Address) kj.1)))
  exact (hencdata.comp (measurable_criticalStoppedSpineData L x)).prodMk
    ((measurable_criticalOffSpineFields L x).prodMk hstarts)

/-- An active sibling in the product-coded stopped data. -/
private abbrev criticalReverseWindowOffSpineSibling (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  kj.1 < d.1 ∧ 1 ≤ kj.2 ∧ kj.2 ≠ d.2.1 kj.1 ∧
    (d.2.2 kj.1).2 ∧ kj.2 ≤ (d.2.2 kj.1).1.1

/-- An active sibling whose birth edge is retained in the last `K` generations. -/
private abbrev criticalReverseWindowDataSibling (K : ℕ) (d : CriticalReverseWindowStoppedData)
    (kj : ℕ × ℕ) : Prop :=
  criticalReverseWindowOffSpineSibling d kj ∧ d.1 - K < kj.1 + 1 ∧
    kj.1 + 1 ≤ d.1

/-- The selected increment at reverse coordinate `i`, a difference of reverse partial sums. -/
private abbrev criticalReverseWindowIncrement (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (i : Fin K) : ℝ :=
  if hi : i.val = 0 then z.2 i
  else z.2 i - z.2 ⟨i.val - 1,
    (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one).trans i.isLt⟩

open scoped Classical in
/-- Assemble the selected litters and original descendant fields in absolute coordinates. -/
private abbrev criticalReverseWindowAssemble (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ))
    (litters : Fin K → Reproduction × ℕ) (fields : (ℕ × ℕ) → ReproductionField) :
    CriticalReverseWindowData :=
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let d : CriticalReverseWindowStoppedData :=
    (K, fun k => if hk : k < K then (litters (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((litters (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  (d,
    (fun kj => if criticalReverseWindowDataSibling K d kj then fields kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K d kj then
        L - (z.2 (reverse kj.1 h.1.1) - z.1) +
          (litters (reverse kj.1 h.1.1)).1.2 (kj.2 - 1)
      else 0))

/-- Retain the last `K` stopped marks and normalize them at the observed reverse path. -/
private abbrev criticalReverseWindowRetain (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) (w : CriticalReverseWindowData) :
    CriticalReverseWindowData :=
  criticalReverseWindowAssemble L K z
    (fun i => ((w.1.2.2 (w.1.1 - (i.val + 1))).1,
      w.1.2.1 (w.1.1 - (i.val + 1))))
    (fun kj => w.2.1 (kj.1 + (w.1.1 - K), kj.2))

private theorem binaryReverseExit_measurableSet_reverseWindowSibling (K : ℕ) (kj : ℕ × ℕ) :
    MeasurableSet {d : CriticalReverseWindowStoppedData |
      criticalReverseWindowDataSibling K d kj} := by
  classical
  by_cases hj : 1 ≤ kj.2
  · have htime : MeasurableSet {d : CriticalReverseWindowStoppedData | kj.1 < d.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hdir : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.1 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_fst.comp measurable_snd)
    have hne : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≠ d.2.1 kj.1} := (measurableSet_eq_fun measurable_const hdir).compl
    have hobs : Measurable (fun d : CriticalReverseWindowStoppedData => d.2.2 kj.1) :=
      (measurable_pi_apply kj.1).comp (measurable_snd.comp measurable_snd)
    have hbool : MeasurableSet {d : CriticalReverseWindowStoppedData |
        (d.2.2 kj.1).2} := measurableSet_eq_fun (measurable_snd.comp hobs) measurable_const
    have hcount : MeasurableSet {d : CriticalReverseWindowStoppedData |
        kj.2 ≤ (d.2.2 kj.1).1.1} := measurableSet_le measurable_const
      (measurable_fst.comp (measurable_fst.comp hobs))
    have hlast : MeasurableSet {d : CriticalReverseWindowStoppedData |
        d.1 - K < kj.1 + 1 ∧ kj.1 + 1 ≤ d.1} :=
      (measurableSet_lt (measurable_fst.sub measurable_const) measurable_const).inter
        (measurableSet_le measurable_const measurable_fst)
    simpa only [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling,
      hj, true_and, Set.inter_def, Set.mem_ofPred_eq, and_assoc] using
    ((((htime.inter hne).inter hbool).inter hcount).inter hlast)
  · simp [criticalReverseWindowDataSibling, criticalReverseWindowOffSpineSibling, hj]

private theorem binaryReverseExit_measurable_reverseWindowRetain
    (L : ℝ) (K : ℕ) (z : ℝ × (Fin K → ℝ)) :
    Measurable (criticalReverseWindowRetain L K z) := by
  classical
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let litter : CriticalReverseWindowData → Fin K → Reproduction × ℕ := fun w i =>
    ((w.1.2.2 (w.1.1 - (i.val + 1))).1, w.1.2.1 (w.1.1 - (i.val + 1)))
  let fields : CriticalReverseWindowData → (ℕ × ℕ) → ReproductionField := fun w kj =>
    w.2.1 (kj.1 + (w.1.1 - K), kj.2)
  let d : CriticalReverseWindowData → CriticalReverseWindowStoppedData := fun w =>
    (K, fun k => if hk : k < K then (litter w (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((litter w (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  have hobsSeq : Measurable (fun w : CriticalReverseWindowData => w.1.2.2) :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hdirSeq : Measurable (fun w : CriticalReverseWindowData => w.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have htime : Measurable (fun w : CriticalReverseWindowData => w.1.1) :=
    measurable_fst.comp measurable_fst
  have hlit : Measurable litter := by
    apply Measurable.of_eval
    intro i
    have hobs : Measurable (fun w : CriticalReverseWindowData =>
        w.1.2.2 (w.1.1 - (i.val + 1))) :=
      (measurable_from_prod_countable_left (f := fun p :
        (ℕ → CriticalReverseWindowObservedReproduction) × ℕ => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        (hobsSeq.prodMk (htime.sub measurable_const))
    have hdir : Measurable (fun w : CriticalReverseWindowData =>
        w.1.2.1 (w.1.1 - (i.val + 1))) :=
      (measurable_from_prod_countable_left (f := fun p : (ℕ → ℕ) × ℕ => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        (hdirSeq.prodMk (htime.sub measurable_const))
    exact (measurable_fst.comp hobs).prodMk hdir
  have hfields : Measurable fields := by
    apply Measurable.of_eval
    intro kj
    have hidx : Measurable (fun w : CriticalReverseWindowData =>
        (kj.1 + (w.1.1 - K), kj.2)) :=
      (measurable_const.add (htime.sub measurable_const)).prodMk measurable_const
    exact (measurable_from_prod_countable_left (f := fun p :
      ((ℕ × ℕ) → ReproductionField) × (ℕ × ℕ) => p.1 p.2)
      (fun n => measurable_pi_apply n)).comp
      ((measurable_fst.comp measurable_snd).prodMk hidx)
  have hd : Measurable d := by
    apply Measurable.prodMk measurable_const
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro k
      by_cases hk : k < K
      · simp only [hk, dite_true]
        exact measurable_snd.comp ((measurable_pi_apply (reverse k hk)).comp hlit)
      · simp [hk]
    · apply Measurable.of_eval
      intro k
      by_cases hk : k < K
      · simp only [hk, dite_true]
        exact (measurable_fst.comp ((measurable_pi_apply (reverse k hk)).comp hlit)).prodMk
          measurable_const
      · simp [hk]
  change Measurable (fun w => (d w,
    (fun kj => if criticalReverseWindowDataSibling K (d w) kj then fields w kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K (d w) kj then
        L - (z.2 (reverse kj.1 h.1.1) - z.1) +
          (litter w (reverse kj.1 h.1.1)).1.2 (kj.2 - 1) else 0)))
  apply Measurable.prodMk hd
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro kj
    exact Measurable.ite ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage hd)
      ((measurable_pi_apply kj).comp hfields) measurable_const
  · apply Measurable.of_eval
    intro kj
    refine Measurable.dite (s := {w | criticalReverseWindowDataSibling K (d w) kj})
      (f := fun w => L - (z.2 (reverse kj.1 w.2.1.1) - z.1) +
        (litter w.1 (reverse kj.1 w.2.1.1)).1.2 (kj.2 - 1))
      (g := fun _ => 0) ?_ measurable_const
      ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage hd)
    have hrev : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        reverse kj.1 w.2.1.1) := by
      by_cases hs : ∃ w : CriticalReverseWindowData,
          criticalReverseWindowDataSibling K (d w) kj
      · obtain ⟨w0, hw0⟩ := hs
        rw [show (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
            reverse kj.1 w.2.1.1) = fun _ => reverse kj.1 hw0.1.1 by
          funext w
          apply Fin.ext
          rfl]
        exact measurable_const
      · let _ : IsEmpty {w | criticalReverseWindowDataSibling K (d w) kj} :=
          ⟨fun w => hs ⟨w.1, w.2⟩⟩
        exact measurable_of_empty _
    have hlitAt : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        litter w.1 (reverse kj.1 w.2.1.1)) :=
      (measurable_from_prod_countable_left (f := fun p :
        (Fin K → Reproduction × ℕ) × Fin K => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp
        ((hlit.comp measurable_subtype_coe).prodMk hrev)
    have hdisp : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        (litter w.1 (reverse kj.1 w.2.1.1)).1.2 (kj.2 - 1)) :=
      (measurable_pi_apply (kj.2 - 1)).comp
        ((measurable_snd.comp measurable_fst).comp hlitAt)
    have hz : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        z.2 (reverse kj.1 w.2.1.1)) :=
      (measurable_from_prod_countable_left (f := fun p : (Fin K → ℝ) × Fin K => p.1 p.2)
        (fun n => measurable_pi_apply n)).comp (measurable_const.prodMk hrev)
    have hterm : Measurable (fun w : {w | criticalReverseWindowDataSibling K (d w) kj} =>
        L - (z.2 (reverse kj.1 w.2.1.1) - z.1)) :=
      measurable_const.sub (hz.sub measurable_const)
    exact hterm.add hdisp

/-- The product law of selected litter marks and original sibling fields at every retained
reverse increment. Inactive fields and starts are totalized by the empty carrier. -/
private abbrev criticalReverseWindowSiblingMarkMeasure (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) : Measure CriticalReverseWindowData :=
  ((Measure.infinitePi fun i : Fin K =>
      criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2)

private theorem measurable_criticalReverseWindowAssemble_uncurry (L : ℝ) (K : ℕ) :
    Measurable (fun q : (ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)) =>
      criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2) := by
  classical
  let reverse (k : ℕ) (hk : k < K) : Fin K := ⟨K - (k + 1), by omega⟩
  let d : ((ℝ × (Fin K → ℝ)) ×
      ((Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField))) →
      CriticalReverseWindowStoppedData := fun q =>
    (K, fun k => if hk : k < K then (q.2.1 (reverse k hk)).2 else 0,
      fun k => if hk : k < K then ((q.2.1 (reverse k hk)).1, true)
        else ((0, fun _ => 0), false))
  have hd : Measurable d := by
    dsimp [d, reverse]
    fun_prop
  change Measurable (fun q => (d q,
    (fun kj => if criticalReverseWindowDataSibling K (d q) kj then q.2.2 kj
      else criticalEmptyField,
      fun kj => if h : criticalReverseWindowDataSibling K (d q) kj then
        L - (q.1.2 (reverse kj.1 h.1.1) - q.1.1) +
          (q.2.1 (reverse kj.1 h.1.1)).1.2 (kj.2 - 1)
      else 0)))
  apply Measurable.prodMk hd
  apply Measurable.prodMk
  · exact Measurable.of_eval fun kj => Measurable.ite
      ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage hd)
      ((measurable_pi_apply kj).comp (measurable_snd.comp measurable_snd)) measurable_const
  · apply Measurable.of_eval
    intro kj
    let f : (d ⁻¹' {d | criticalReverseWindowDataSibling K d kj}) → ℝ := fun c =>
      L - (c.1.1.2 (reverse kj.1 (show criticalReverseWindowDataSibling K (d c.1) kj from
        c.2).1.1) - c.1.1.1) +
        (c.1.2.1 (reverse kj.1 (show criticalReverseWindowDataSibling K (d c.1) kj from
          c.2).1.1)).1.2 (kj.2 - 1)
    have hf : Measurable f := by
      by_cases hkj : kj.1 < K
      · let j : Fin K := ⟨K - (kj.1 + 1), by omega⟩
        have hf_eq : f = fun c =>
            L - (c.1.1.2 j - c.1.1.1) + (c.1.2.1 j).1.2 (kj.2 - 1) := by
          funext c
          rfl
        rw [hf_eq]
        fun_prop
      · have hempty : d ⁻¹' {d | criticalReverseWindowDataSibling K d kj} = ∅ := by
          ext c
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false]
          intro hc
          have hle := hc.2.2
          dsimp [d] at hle
          omega
        exact @measurable_of_empty _ _ _ _ (by rw [hempty]; infer_instance) f
    let g : ((d ⁻¹' {d | criticalReverseWindowDataSibling K d kj})ᶜ : Set _) → ℝ :=
      fun _ => 0
    have hg : Measurable g := measurable_const
    simpa only [g, Set.mem_preimage, Set.mem_ofPred_eq] using Measurable.dite hf hg
      ((binaryReverseExit_measurableSet_reverseWindowSibling K kj).preimage hd)

private theorem measurable_criticalReverseWindowAssemble (L : ℝ) (K : ℕ)
    (z : ℝ × (Fin K → ℝ)) :
    Measurable (fun p : (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField) =>
      criticalReverseWindowAssemble L K z p.1 p.2) :=
  (measurable_criticalReverseWindowAssemble_uncurry L K).comp
    (measurable_const.prodMk measurable_id)

private theorem measurable_measure_pi_param {α ι : Type} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.pi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi
  rintro s ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (hμ i)

private theorem measurable_infinitePi_param {α ι : Type} [MeasurableSpace α]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  rw [measurableCylinders.eq_cylinder hs]
  simp_rw [Measure.infinitePi_cylinder _ (measurableCylinders.measurableSet hs)]
  exact Measure.measurable_measure.1
    (measurable_measure_pi_param (fun a (i : measurableCylinders.finset hs) => μ a i)
      (fun i => hμ i)) _ (measurableCylinders.measurableSet hs)

private theorem measurable_criticalReverseWindowSiblingMarkMeasure (L : ℝ) (K : ℕ) :
    Measurable (criticalReverseWindowSiblingMarkMeasure L K) := by
  let _ : IsProbabilityMeasure (criticalMarkedTiltedFieldLaw 0) :=
    criticalMarkedTiltedFieldLaw_probability 0
  let _ : IsMarkovKernel criticalSelectedIncrementSiblingKernel := by
    dsimp [criticalSelectedIncrementSiblingKernel]
    infer_instance
  let Z := ℝ × (Fin K → ℝ)
  let P := (Fin K → Reproduction × ℕ) × ((ℕ × ℕ) → ReproductionField)
  let μ : Z → Measure P := fun z =>
    (Measure.infinitePi fun i : Fin K =>
      criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)).prod
      (Measure.infinitePi fun _ : ℕ × ℕ => fieldLaw sharedShiftCriticalBinaryLaw)
  have hmarks : Measurable (fun z : Z => Measure.infinitePi fun i : Fin K =>
      criticalSelectedIncrementSiblingKernel (criticalReverseWindowIncrement K z i)) := by
    apply measurable_infinitePi_param
    intro i
    exact criticalSelectedIncrementSiblingKernel.measurable.comp (by
      change Measurable (fun z : ℝ × (Fin K → ℝ) => criticalReverseWindowIncrement K z i)
      classical
      unfold criticalReverseWindowIncrement
      fun_prop)
  have hprod : Measurable μ := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_prod.symm isPiSystem_prod
    rintro _ ⟨s, hs, t, ht, rfl⟩
    dsimp [μ]
    simp_rw [Measure.prod_prod]
    exact (Measure.measurable_measure.1 hmarks s hs).mul measurable_const
  let κ : Kernel Z P := ⟨μ, hprod⟩
  let _ : IsMarkovKernel κ := ⟨fun z => by
    dsimp [κ, μ]
    infer_instance⟩
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun z : Z => (μ z).map
    (fun p => criticalReverseWindowAssemble L K z p.1 p.2) s)
  have hmap (z : Z) : (μ z).map
      (fun p => criticalReverseWindowAssemble L K z p.1 p.2) s =
      μ z ((fun p => criticalReverseWindowAssemble L K z p.1 p.2) ⁻¹' s) :=
    Measure.map_apply (measurable_criticalReverseWindowAssemble L K z) hs
  simp_rw [hmap]
  change Measurable (fun z : Z => κ z (Prod.mk z ⁻¹' {q : Z × P |
    criticalReverseWindowAssemble L K q.1 q.2.1 q.2.2 ∈ s}))
  exact Kernel.measurable_kernel_prodMk_left
    ((measurable_criticalReverseWindowAssemble_uncurry L K) hs)

end BGW.BranchingRandomWalk
