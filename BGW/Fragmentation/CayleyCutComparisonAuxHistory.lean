/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxClock
import BGW.Fragmentation.CayleyCutComparisonAuxOutput
import BGW.Fragmentation.CayleyCutComparisonAuxMeasure
import BGW.Fragmentation.CayleyCutComparisonAuxHistoryPlan
import BGW.Fragmentation.CayleyCutComparisonAuxRace
import BGW.Fragmentation.CayleyCutComparisonAuxPrefixDeadline

/-! The common-clock history and its marginal laws. -/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Probability

noncomputable section

open scoped ENNReal
open Set

private abbrev Atom (n k : ℕ) :=
  RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ

private theorem marked_atom_of_history_atom {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} (hm : ∀ᵐ r ∂μ, r.targets = targets)
    (hh : ∀ h : RawCallHistory n, μ {r | r.history = h} =
      if h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets then rawHistoryMass h
      else 0)
    (o : Atom n k) :
    μ.map (fun r => rawMarkedOutput r.targets r.history) {o} = rawOutputMass targets o := by
  classical
  let _ := CayleyCutComparisonAux.countable_rawCallHistory n
  let F (r : CommonClockRun n k) := rawMarkedOutput r.targets r.history
  let G (r : CommonClockRun n k) := rawMarkedOutput targets r.history
  have hp : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hF : Measurable F := by
    let obs (p : (Fin k → Fin n) × RawCallHistory n) := rawMarkedOutput p.1 p.2
    exact (CayleyCutComparisonAux.measurable_of_countable_discrete_prod obs).comp
      (hp.snd.fst.prodMk hp.snd.snd.fst)
  let A (h : RawCallHistory n) : Set (CommonClockRun n k) :=
    if rawMarkedOutput targets h = o then {r | r.history = h} else ∅
  have ha (h : RawCallHistory n) : MeasurableSet (A h) := by
    unfold A
    split
    · exact hp.snd.snd.fst (measurableSet_singleton _)
    · exact MeasurableSet.empty
  have hd : Pairwise (fun a b => Disjoint (A a) (A b)) := by
    intro a b hab
    unfold A
    split <;> split <;> try simp
    exact Set.disjoint_left.mpr fun _ hr hr' => hab (hr.symm.trans hr')
  have hA : G ⁻¹' {o} = ⋃ h, A h := by
    ext r
    constructor
    · intro hr
      have he : rawMarkedOutput targets r.history = o := hr
      exact mem_iUnion.mpr ⟨r.history, by simp [A, he]⟩
    · intro hr
      obtain ⟨h, hr⟩ := mem_iUnion.mp hr
      unfold A at hr
      split at hr
      · rename_i he
        change r.history = h at hr
        change rawMarkedOutput targets r.history = o
        rw [hr]
        exact he
      · exact hr.elim
  rw [Measure.map_apply hF (measurableSet_singleton o)]
  have he : F ⁻¹' {o} =ᵐ[μ] G ⁻¹' {o} := by
    filter_upwards [hm] with r hr
    simp [F, G, hr]
  rw [measure_congr he, hA, measure_iUnion hd ha]
  unfold rawOutputMass
  apply tsum_congr
  intro h
  by_cases ho : rawMarkedOutput targets h = o <;> simp [A, ho, hh]


private theorem ae_history_targets {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam)
    (hlam : 0 < lam) : ∀ᵐ r ∂μ, r.targets = targets := by
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  let P (r : CommonClockRun n k) := (r.input, r.targets, r.clocks)
  have hc : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hp : Measurable P := hc.fst.prodMk (hc.snd.fst.prodMk hc.snd.snd.snd)
  apply (ae_map_iff hp.aemeasurable (p := fun z => z.2.1 = targets)
    (measurable_snd.fst (measurableSet_singleton targets))).mp
  rw [show μ.map P = cayleyInputClockLaw targets lam from hμ.2.1]
  unfold cayleyInputClockLaw
  have hdirac : ∀ᵐ m ∂Measure.dirac targets, m = targets :=
    (ae_dirac_iff (measurableSet_singleton targets)).mpr rfl
  have hinner : ∀ᵐ z ∂(Measure.dirac targets).prod (cayleyClockSourceLaw n lam),
      z.1 = targets :=
    (Measure.ae_prod_iff_ae_ae (measurable_fst (measurableSet_singleton targets))).mpr
      (hdirac.mono fun _ hm => Filter.Eventually.of_forall fun _ => hm)
  exact (Measure.ae_prod_iff_ae_ae (measurable_snd.fst (measurableSet_singleton targets))).mpr
    (Filter.Eventually.of_forall fun _ => hinner)

private abbrev ClockSource (n k : ℕ) :=
  LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)

private abbrev historyCutEdge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (f : FirstCallHistory s) (j : Fin s.q) : Sym2 (Fin n) :=
  s((f.blocks.detachedRoot j).val, (f.attachment j).val)

private theorem measurable_historyClocked {n : ℕ} (h : RawCallHistory n) :
    ∀ a : (CayleyClockLabel n → ℝ) → ℝ, Measurable a →
      Measurable (fun c => h.ClockedBy (fun e => c (.inl e)) (fun x => c (.inr x)) (a c)) := by
  let M (h : RawCallHistory n) : Prop :=
    ∀ a : (CayleyClockLabel n → ℝ) → ℝ, Measurable a →
      Measurable (fun c => h.ClockedBy (fun e => c (.inl e)) (fun x => c (.inr x)) (a c))
  refine RawCallHistory.rec (motive_1 := M)
    (motive_2 := fun h => h.elim True M) ?_ trivial (fun _ ih => ih) h
  intro V marks x s first children ih a ha
  have hedge (e : Sym2 (Fin n)) :
      Measurable (fun c : CayleyClockLabel n → ℝ => c (.inl e)) := measurable_pi_apply _
  have hstop : Measurable (fun c : CayleyClockLabel n → ℝ => a c + c (.inr x.val)) :=
    ha.add (measurable_pi_apply _)
  have hfirst : Measurable (fun c : CayleyClockLabel n → ℝ =>
      first.ClockedBy (fun e => c (.inl e)) (fun x => c (.inr x)) (a c)) := by
    simp only [FirstCallHistory.clockedBy_iff]
    exact (Measurable.forall fun j => ha.lt (hedge (historyCutEdge first j))).and
      ((Measurable.forall fun j => (hedge (historyCutEdge first j)).lt hstop).and
        ((Measurable.forall fun j =>
          Measurable.forall fun (u : V) => Measurable.forall fun (v : V) =>
            measurable_const.imp (measurable_const.imp (measurable_const.imp
              (measurable_const.imp
                ((hedge (historyCutEdge first j)).lt (hedge s(u.val, v.val))))))).and
          (Measurable.forall fun (u : V) => Measurable.forall fun (v : V) =>
            measurable_const.imp (measurable_const.imp (measurable_const.imp
              (hstop.lt (hedge s(u.val, v.val))))))))
  change Measurable (fun c => (RawCallHistory.mk V marks x s first children).ClockedBy
    (fun e => c (.inl e)) (fun x => c (.inr x)) (a c))
  simp only [RawCallHistory.clockedBy_mk]
  refine hfirst.and (Measurable.forall fun j => ?_)
  have hj := ih j
  cases hchild : children j with
  | none => exact measurable_const
  | some child =>
    rw [hchild] at hj
    exact hj _ (hedge (historyCutEdge first j))

private theorem measurable_validHistoryFiber {n k : ℕ} (h : RawCallHistory n) :
    Measurable (fun source : ClockSource n k => (CommonClockRun.ofHistory source h).Valid) := by
  have hc := (measurable_historyClocked h (fun _ => 0) measurable_const).comp
    (measurable_snd.snd : Measurable (fun z : ClockSource n k => z.2.2))
  have hm : Measurable (fun source : ClockSource n k =>
      h.targets = canonicalTargets source.2.1) :=
    (measurable_of_countable (fun marks : Fin k → Fin n => h.targets = canonicalTargets marks)).comp
      measurable_snd.fst
  have ht : Measurable (fun source : ClockSource n k =>
      h.inputTree.1 = source.1.1.comap Subtype.val) :=
    (measurable_of_countable (fun tree : LabelledTree n =>
      h.inputTree.1 = tree.1.comap Subtype.val)).comp measurable_fst
  simp only [CommonClockRun.Valid, CommonClockRun.ofHistory]
  exact (Measurable.forall fun e => measurable_const.lt
    ((measurable_pi_apply (Sum.inl e : CayleyClockLabel n)).comp measurable_snd.snd)).and
    ((Measurable.forall fun x => measurable_const.lt
      ((measurable_pi_apply (Sum.inr x : CayleyClockLabel n)).comp measurable_snd.snd)).and
      (measurable_const.and (measurable_const.and (hm.and (ht.and hc)))))

private theorem selector_of_ae_unique_history {n k : ℕ} (hn : 1 ≤ n)
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ᵐ source ∂cayleyInputClockLaw targets lam,
      ∃! hist : RawCallHistory n, (CommonClockRun.ofHistory source hist).Valid) :
    ∃ select : ClockSource n k → RawCallHistory n,
      Measurable select ∧ CommonClockLaw ((cayleyInputClockLaw targets lam).map
        (fun source => CommonClockRun.ofHistory source (select source))) targets lam := by
  let _ := CayleyCutComparisonAux.countable_rawCallHistory n
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  let μ := cayleyInputClockLaw targets lam
  have : IsProbabilityMeasure μ := by
    unfold μ cayleyInputClockLaw
    infer_instance
  obtain ⟨sel, hsel, hvalid⟩ := CayleyCutComparisonAux.measurableSelect_of_ae_existsUnique
    (μ := μ) (fun source hist => (CommonClockRun.ofHistory source hist).Valid)
    (fun hist => (measurable_validHistoryFiber hist).setOf) h
  let F (z : ClockSource n k) := CommonClockRun.ofHistory z (sel z)
  have hfclock (z : ClockSource n k) : (F z).clocks = z.2.2 := by
    funext l
    cases l <;> rfl
  have hF : Measurable F := by
    rw [show instMeasurableSpaceCommonClockRun n k = _ from rfl, measurable_comap_iff]
    change Measurable (fun z : ClockSource n k => (z.1, z.2.1, sel z, (F z).clocks))
    simp only [hfclock]
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk (hsel.prodMk measurable_snd.snd))
  let project (r : CommonClockRun n k) := (r.input, r.targets, r.clocks)
  have hFields : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hproj : Measurable project :=
    hFields.fst.prodMk (hFields.snd.fst.prodMk hFields.snd.snd.snd)
  have hmv : Measurable (fun r : CommonClockRun n k => r.Valid) := by
    let fiber (z : RawCallHistory n × ClockSource n k) :=
      (CommonClockRun.ofHistory z.2 z.1).Valid
    have hf : Measurable fiber := CayleyCutComparisonAux.measurable_of_countable_sections _
      measurable_validHistoryFiber
    exact hf.comp (hFields.snd.snd.fst.prodMk hproj)
  refine ⟨sel, hsel, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr ‹_›, ?_, ?_⟩
  · rw [Measure.map_map hproj hF]
    rw [show project ∘ F = id from funext fun z => Prod.ext rfl (Prod.ext rfl (hfclock z)),
      Measure.map_id]
  · exact (ae_map_iff hF.aemeasurable hmv.setOf).mpr hvalid

private theorem ae_cayleyClockSource_pos {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ c ∂cayleyClockSourceLaw n lam, ∀ l, 0 < c l := by
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : CayleyClockLabel n, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  rw [ae_all_iff]
  intro l
  let f (c : CayleyClockLabel n → ℝ) := c l
  apply ae_of_ae_map (show Measurable f from measurable_pi_apply l).aemeasurable
  rw [show (cayleyClockSourceLaw n lam).map f = expMeasure lam from
    (measurePreserving_eval (fun _ : CayleyClockLabel n => expMeasure lam) l).map_eq]
  exact (mem_ae_iff_prob_eq_one measurableSet_Ioi).mpr
    (by simpa using expMeasure_Ioi_of_nonneg hlam (le_refl 0))

private theorem map_clockSource {n k : ℕ} (hn : 1 ≤ n) (targets : Fin k → Fin n)
    {lam : ℝ} (hlam : 0 < lam) :
    (cayleyInputClockLaw targets lam).map (fun z => z.2.2) = cayleyClockSourceLaw n lam := by
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  change (cayleyInputClockLaw targets lam).map (Prod.snd ∘ Prod.snd) = _
  rw [← Measure.map_map measurable_snd measurable_snd, cayleyInputClockLaw,
    Measure.map_snd_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]

/-- Almost every source sample determines a unique valid recursive history. -/
private theorem ae_existsUnique_validHistory {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ source ∂cayleyInputClockLaw targets lam,
      ∃! h : RawCallHistory n, (CommonClockRun.ofHistory source h).Valid := by
  classical
  have hc : ∀ᵐ z ∂cayleyInputClockLaw targets lam,
      (∀ l, 0 < z.2.2 l) ∧ Function.Injective z.2.2 ∧
        ∀ x start e,
          CayleyCutComparisonAux.activationTime z.2.2 start + z.2.2 (.inr x) ≠
            z.2.2 (.inl e) := by
    have hp : ∀ᵐ c ∂cayleyClockSourceLaw n lam,
        (∀ l, 0 < c l) ∧ Function.Injective c ∧
          ∀ x start e,
            CayleyCutComparisonAux.activationTime c start + c (.inr x) ≠ c (.inl e) :=
      (ae_cayleyClockSource_pos hlam).and
        ((CayleyCutComparisonAux.ae_cayleyClockSource_no_ties hlam).mono
          fun _ h => ⟨h.1, h.2.1⟩)
    rw [← map_clockSource hn targets hlam] at hp
    exact ae_of_ae_map measurable_snd.snd.aemeasurable hp
  filter_upwards [hc] with source hsource
  let T := source.1
  let edge (e : Sym2 (Fin n)) := source.2.2 (.inl e)
  let stop (x : Fin n) := source.2.2 (.inr x)
  let V : Finset (Fin n) := Finset.univ
  let marks := canonicalTargets source.2.1
  have hne : marks ≠ [] := by
    intro he
    have hm : source.2.1 ⟨0, hk⟩ ∈ marks := by simp [marks, canonicalTargets]
    rw [he] at hm
    exact List.not_mem_nil hm
  let hom : T.val →g T.val.induce (V : Set (Fin n)) :=
    ⟨fun i => ⟨i, Finset.mem_univ _⟩, fun h => h⟩
  have hconn : (T.val.induce (V : Set (Fin n))).Preconnected :=
    fun u v => (T.property.connected u.val v.val).map hom
  obtain ⟨h, hV, hm, hg, hv, hclock⟩ := CayleyCutComparisonAux.exists_clocked_rawHistory
    T.val T.property.isAcyclic edge stop
    (fun e e' he => Sum.inl_injective (hsource.2.1 he)) hsource.2.2
    V marks (fun _ _ => Finset.mem_univ _) hne none hconn
    (fun u v _ => hsource.1 (.inl s(u.val, v.val)))
  refine ⟨h, ⟨fun e => hsource.1 (.inl e), fun x => hsource.1 (.inr x),
    hv, hV, hm, hg, hclock⟩, ?_⟩
  intro g hvalid
  exact CayleyCutComparisonAux.clocked_rawHistory_unique T.val edge stop g h 0
    (hvalid.2.2.2.1.trans hV.symm) (hvalid.2.2.2.2.1.trans hm.symm)
    hvalid.2.2.2.2.2.1 hg hvalid.2.2.1 hv hvalid.2.2.2.2.2.2 hclock

/-- A measurable selector of histories on the positive-size, positive-rate source. Its choices on
exceptional source inputs are immaterial. Pairing its selected history with the original input,
targets and clocks gives the common-clock coupling by pushforward. -/
theorem exists_commonClockRunSelector {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam) :
    ∃ select :
        (LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) → RawCallHistory n,
      Measurable select ∧
        CommonClockLaw
          ((cayleyInputClockLaw targets lam).map
            (fun source => CommonClockRun.ofHistory source (select source))) targets lam := by
  exact selector_of_ae_unique_history hn targets hlam
    (ae_existsUnique_validHistory hn hk targets hlam)

/-- The uniform-input cutting recursion and original edge cuts admit a common-clock law. -/
theorem exists_commonClockLaw {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ : Measure (CommonClockRun n k), CommonClockLaw μ targets lam := by
  obtain ⟨select, _, hμ⟩ := exists_commonClockRunSelector hn hk targets hlam
  exact ⟨(cayleyInputClockLaw targets lam).map
    (fun source => CommonClockRun.ofHistory source (select source)), hμ⟩

private def fullVertexEquiv {n : ℕ} {V : Finset (Fin n)} (hV : V = Finset.univ) : V ≃ Fin n :=
  ⟨Subtype.val, fun x => ⟨x, hV.symm ▸ Finset.mem_univ _⟩,
    fun _ => Subtype.ext rfl, fun _ => rfl⟩

private def inputTreeEquiv {n : ℕ} {V : Finset (Fin n)} (hV : V = Finset.univ) :
    LabelledTree n ≃ CayleyTreeOn V where
  toFun T :=
    ⟨T.val.comap Subtype.val, (SimpleGraph.Iso.comap (fullVertexEquiv hV) T.val).isTree_iff.mpr T.2⟩
  invFun T := ⟨T.val.comap (fullVertexEquiv hV).symm,
    (SimpleGraph.Iso.comap (fullVertexEquiv hV).symm T.val).isTree_iff.mpr T.2⟩
  left_inv T := by
    apply Subtype.ext
    ext x y
    rfl
  right_inv T := by
    apply Subtype.ext
    ext x y
    rfl

private theorem measure_history_of_clocked_mass {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam)
    (hlam : 0 < lam) (h : RawCallHistory n)
    (hweight : h.Valid → h.vertices = Finset.univ → h.targets = canonicalTargets targets →
      cayleyClockSourceLaw n lam {c | h.ClockedBy (fun e => c (.inl e))
        (fun x => c (.inr x)) 0} = rawProcessWeight h) :
    μ {run | run.history = h} =
      if h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets then
        rawHistoryMass h else 0 := by
  classical
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  by_cases hs : h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets
  · rw [ite_eq_left hs]
    by_cases hv : h.Valid
    · let P (r : CommonClockRun n k) := (r.input, r.targets, r.clocks)
      let E := inputTreeEquiv hs.1
      let T := E.symm h.inputTree
      let C : Set (CayleyClockLabel n → ℝ) :=
        {c | h.ClockedBy (fun e => c (.inl e)) (fun x => c (.inr x)) 0}
      have hc : MeasurableSet C :=
        (measurable_historyClocked h (fun _ => 0) measurable_const).setOf
      have ht : h.inputTree.val = T.val.comap Subtype.val :=
        congrArg Subtype.val (E.apply_symm_apply h.inputTree).symm
      have hp₀ : Measurable (fun r : CommonClockRun n k =>
          (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
      have hp : Measurable P := hp₀.fst.prodMk (hp₀.snd.fst.prodMk hp₀.snd.snd.snd)
      have hr : {r | r.history = h} =ᵐ[μ] P ⁻¹' ({T} ×ˢ ({targets} ×ˢ C)) := by
        filter_upwards [hμ.2.2, ae_history_targets hμ hlam] with r hr hm
        apply propext
        constructor
        · intro hh
          change r.history = h at hh
          have hg := hr.2.2.2.2.2.1
          have hc' := hr.2.2.2.2.2.2
          rw [hh] at hg hc'
          have hT : r.input = T := E.injective (Subtype.ext (hg.symm.trans ht))
          exact ⟨hT, hm, hc'⟩
        · intro hh
          obtain ⟨hT, _, hc'⟩ := hh
          change r.input = T at hT
          change h.ClockedBy r.edgeClock r.stopClock 0 at hc'
          exact CayleyCutComparisonAux.clocked_rawHistory_unique r.input.val r.edgeClock
            r.stopClock r.history h 0 (hr.2.2.2.1.trans hs.1.symm)
            (hr.2.2.2.2.1.trans (congrArg canonicalTargets hm) |>.trans hs.2.symm)
            hr.2.2.2.2.2.1 (by rwa [hT]) hr.2.2.1 hv hr.2.2.2.2.2.2 hc'
      rw [measure_congr hr, ← Measure.map_apply hp
        ((measurableSet_singleton T).prod ((measurableSet_singleton targets).prod hc)),
        show μ.map P = cayleyInputClockLaw targets lam from hμ.2.1,
        cayleyInputClockLaw, Measure.prod_prod, Measure.prod_prod,
        Measure.dirac_apply_of_mem (mem_singleton targets),
        one_mul]
      have hcard := Nat.card_congr E
      rw [rawHistoryMass, ite_eq_left hv, ← hcard,
        show cayleyClockSourceLaw n lam C = rawProcessWeight h from hweight hv hs.1 hs.2,
        uniformCayleyLaw, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ T)]
      simp [Nat.card_eq_fintype_card]
    · rw [rawHistoryMass, ite_eq_right hv]
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hμ.2.2] with r hr e
      change r.history = h at e
      exact hv (e ▸ hr.2.2.1)
  · rw [ite_eq_right hs]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hμ.2.2, ae_history_targets hμ hlam] with r hr hm e
    change r.history = h at e
    apply hs
    exact ⟨e ▸ hr.2.2.2.1, e ▸ (hr.2.2.2.2.1.trans (congrArg canonicalTargets hm))⟩

open scoped Classical in
/-- The history atom under the common-clock measure has the discrete recursion mass at the
prescribed full input block and canonical target list, and is zero otherwise. -/
theorem CommonClockLaw.measure_history {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam)
    (hlam : 0 < lam) (h : RawCallHistory n) :
    μ {run | run.history = h} =
      if h.vertices = Finset.univ ∧ h.targets = canonicalTargets targets then
        rawHistoryMass h else 0 := by
  apply measure_history_of_clocked_mass hμ hlam h
  intro hv hV _
  let E := inputTreeEquiv hV
  let T := E.symm h.inputTree
  exact CayleyCutComparisonAux.measure_clocked_rawHistory hlam T.val T.property.isAcyclic h hv
    (congrArg Subtype.val (E.apply_symm_apply h.inputTree).symm)
    (ae_cayleyClockSource_pos hlam)

/-- The joint output atom under the same common-clock measure has fresh rooted Cayley mass,
using all original target marks in the distance matrix. -/
private theorem measure_markedOutput_of_rawFresh {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam)
    (hlam : 0 < lam) (hraw : ∀ o, rawOutputMass targets o = freshOutputMass targets o)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    μ.map (fun run => rawMarkedOutput run.targets run.history) {o} =
      freshOutputMass targets o := by
  rw [marked_atom_of_history_atom (ae_history_targets hμ hlam)
    (CommonClockLaw.measure_history hμ hlam)]
  exact hraw o

/-- The joint output atom under the same common-clock measure has fresh rooted Cayley mass,
using all original target marks in the distance matrix. -/
theorem CommonClockLaw.measure_markedOutput {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam)
    (hlam : 0 < lam)
    (o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) :
    μ.map (fun run => rawMarkedOutput run.targets run.history) {o} =
      freshOutputMass targets o := by
  by_cases hk : 1 ≤ k
  · have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (targets ⟨0, hk⟩).isLt)
    exact measure_markedOutput_of_rawFresh hμ hlam
      (rawOutputMass_eq_freshOutputMass_with_replacement hn hk targets) o
  · have hzero : k = 0 := by omega
    subst k
    let _ := hμ.1
    have hempty : ∀ᵐ r ∂μ, False := by
      filter_upwards [hμ.2.2] with r hr
      have hv := hr.2.2.1
      have hm : r.history.targets = [] := by
        rw [hr.2.2.2.2.1, canonicalTargets]
        rfl
      generalize r.history = h at hv hm
      rcases h with ⟨V, marks, x, shape, first, children⟩
      rw [RawCallHistory.valid_mk] at hv
      cases marks with
      | nil => cases hv.1
      | cons a marks =>
        change a.val :: marks.map Subtype.val = [] at hm
        cases hm
    exact (IsProbabilityMeasure.ne_zero μ (by simpa using hempty)).elim

end

end BGW.Fragmentation
