/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxDiscrete
public import BGW.Probability.CompetingClocks
import BGW.Fragmentation.CayleyCutComparisonAuxGraph
import BGW.Fragmentation.CayleyCutComparisonAuxMeasure
import BGW.Fragmentation.CayleyCutComparisonAuxRace

/-! Common source clocks, valid recorded histories, and the early-stop bound.

The source law consists of independent exponential edge and auxiliary-stop clocks. History validity
records the graph, target and clock conditions. The final theorem bounds the probability of stopping
before a given horizon.
-/

@[expose] public section

namespace BGW.Fragmentation

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance BGW.Probability
open scoped BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Original edges and per-label auxiliary stops share one finite clock-label type. -/
abbrev CayleyClockLabel (n : ℕ) := Sym2 (Fin n) ⊕ Fin n
/-- Raw call data together with its input tree, sampled targets and common clocks. -/
structure CommonClockRun (n k : ℕ) where
  /-- Original input tree. -/ input : LabelledTree n
  /-- Original ordered marks. -/ targets : Fin k → Fin n
  /-- Recorded recursive history. -/ history : RawCallHistory n
  /-- Absolute times of original edge cuts. -/ edgeClock : Sym2 (Fin n) → ℝ
  /-- Stop durations from pivot activation. -/ stopClock : Fin n → ℝ
/-- The original edge removed at a recorded detached block. -/
private def FirstCallHistory.cutEdge {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s) (j : Fin s.q) : Sym2 (Fin n) :=
  s((h.blocks.detachedRoot j).1, (h.attachment j).1)
/-- Membership in the current pivot component before detached block `j` is cut. -/
private def OrderedBlockShape.InSuffix {n : ℕ} {V : Finset (Fin n)} {x : V}
    (s : OrderedBlockShape V x) (j : Fin (s.q + 1)) (u : Fin n) : Prop :=
  ∃ ℓ : Fin (s.q + 1), j ≤ ℓ ∧ u ∈ (s.blocks ℓ).vertices
/-- A first call follows the residual original edge clocks and its own stop. At each cut, every
other edge in the current component and the stop are strictly later. The stop precedes every
remaining terminal edge. The run validity predicate supplies positive clock durations. -/
@[no_expose]
def FirstCallHistory.ClockedBy {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s)
    (edgeClock : Sym2 (Fin n) → ℝ) (stopClock : Fin n → ℝ) (activation : ℝ) : Prop :=
  (∀ j : Fin s.q, activation < edgeClock (h.cutEdge j)) ∧
  (∀ j : Fin s.q, edgeClock (h.cutEdge j) < activation + stopClock x.1) ∧
  (∀ (j : Fin s.q) (u v : V), h.input.1.Adj u v →
    s.InSuffix j.castSucc u.1 → s.InSuffix j.castSucc v.1 →
    h.cutEdge j ≠ s(u.1, v.1) →
    edgeClock (h.cutEdge j) < edgeClock s(u.1, v.1)) ∧
  (∀ u v : V, h.input.1.Adj u v →
    u.1 ∈ (s.blocks (Fin.last s.q)).vertices →
    v.1 ∈ (s.blocks (Fin.last s.q)).vertices →
    activation + stopClock x.1 < edgeClock s(u.1, v.1))
/-- Public characterization of a clocked first call, without exposing the private cut-edge and
suffix implementation helpers. -/
theorem FirstCallHistory.clockedBy_iff {n : ℕ} {V : Finset (Fin n)} {x : V}
    {s : OrderedBlockShape V x} (h : FirstCallHistory s)
    (edgeClock : Sym2 (Fin n) → ℝ) (stopClock : Fin n → ℝ) (activation : ℝ) :
    h.ClockedBy edgeClock stopClock activation ↔
      let cutEdge (j : Fin s.q) := s((h.blocks.detachedRoot j).1, (h.attachment j).1)
      let inSuffix (j : Fin (s.q + 1)) (u : Fin n) :=
        ∃ ℓ : Fin (s.q + 1), j ≤ ℓ ∧ u ∈ (s.blocks ℓ).vertices
      (∀ j : Fin s.q, activation < edgeClock (cutEdge j)) ∧
      (∀ j : Fin s.q, edgeClock (cutEdge j) < activation + stopClock x.1) ∧
      (∀ (j : Fin s.q) (u v : V), h.input.1.Adj u v →
        inSuffix j.castSucc u.1 → inSuffix j.castSucc v.1 →
        cutEdge j ≠ s(u.1, v.1) →
        edgeClock (cutEdge j) < edgeClock s(u.1, v.1)) ∧
      (∀ u v : V, h.input.1.Adj u v →
        u.1 ∈ (s.blocks (Fin.last s.q)).vertices →
        v.1 ∈ (s.blocks (Fin.last s.q)).vertices →
        activation + stopClock x.1 < edgeClock s(u.1, v.1)) := by
  rfl
/-- Recursive calls use residual original clocks. A child starts at its parent's detachment time.
Its stop is the activation time plus its pivot's positive stop duration. -/
@[no_expose]
def RawCallHistory.ClockedBy {n : ℕ} (edgeClock : Sym2 (Fin n) → ℝ)
    (stopClock : Fin n → ℝ) : RawCallHistory n → ℝ → Prop :=
  RawCallHistory.rec (motive_1 := fun _ => ℝ → Prop)
    (motive_2 := fun _ => Option (ℝ → Prop))
    (fun _ _ _ s first children children_clocked activation =>
      first.ClockedBy edgeClock stopClock activation ∧ ∀ j : Fin s.q,
        match children j, children_clocked j with
        | some _, some child_clocked =>
            child_clocked (edgeClock (first.cutEdge j))
        | none, none => True
        | _, _ => False)
    Option.none (fun _ clocked => some clocked)
/-- Clockedness for an explicit first call, with each child activated at its detachment. -/
@[simp] theorem RawCallHistory.clockedBy_mk {n : ℕ} {V : Finset (Fin n)} {x : V}
    (targets : List V) (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n))
    (edgeClock : Sym2 (Fin n) → ℝ) (stopClock : Fin n → ℝ) (activation : ℝ) :
    (RawCallHistory.mk V targets x s first children).ClockedBy edgeClock stopClock activation ↔
      first.ClockedBy edgeClock stopClock activation ∧ ∀ j : Fin s.q,
        match children j with
        | none => True
        | some child => child.ClockedBy edgeClock stopClock
            (edgeClock s((first.blocks.detachedRoot j).1, (first.attachment j).1)) := by
  change (_ ∧ _) ↔ _
  refine and_congr_right (fun _ => forall_congr' fun j => ?_)
  dsimp only
  cases children j <;> rfl
/-- All clock coordinates viewed on the common finite label type. -/
def CommonClockRun.clocks {n k : ℕ} (run : CommonClockRun n k) : CayleyClockLabel n → ℝ :=
  Sum.elim run.edgeClock run.stopClock
/-- Validity ties the history to the input graph, first-occurrence targets and positive source
clocks. The top block graph is the restriction of the input along inclusion into `Fin n`. -/
def CommonClockRun.Valid {n k : ℕ} (run : CommonClockRun n k) : Prop :=
  (∀ e, 0 < run.edgeClock e) ∧ (∀ x, 0 < run.stopClock x) ∧
  run.history.Valid ∧ run.history.vertices = Finset.univ ∧
  run.history.targets = canonicalTargets run.targets ∧
  run.history.inputTree.1 = run.input.1.comap Subtype.val ∧
  run.history.ClockedBy run.edgeClock run.stopClock 0
/-- The σ-algebra induced by the discrete input, targets and history and the Borel clocks. -/
instance instMeasurableSpaceCommonClockRun (n k : ℕ) : MeasurableSpace (CommonClockRun n k) :=
  MeasurableSpace.comap (fun run : CommonClockRun n k =>
    (run.input, run.targets, run.history, run.clocks)) inferInstance
/-- Assemble a run from a source sample and a selected history. -/
def CommonClockRun.ofHistory {n k : ℕ}
    (source : LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ))
    (history : RawCallHistory n) : CommonClockRun n k where
  input := source.1
  targets := source.2.1
  history := history
  edgeClock := fun e => source.2.2 (.inl e)
  stopClock := fun x => source.2.2 (.inr x)
/-- Independent rate-`λ` exponential coordinates on all edge and stop labels. The probability
law and residual formulas use positive rates. For `n > 0`, a nonpositive rate gives the zero clock
measure and cannot yield a `CommonClockLaw`. At `n = 0`, the clock product is empty. -/
def cayleyClockSourceLaw (n : ℕ) (lam : ℝ) : Measure (CayleyClockLabel n → ℝ) :=
  Measure.pi fun _ : CayleyClockLabel n => expMeasure lam
/-- Independent exponential source coordinates form a probability law for positive rate. -/
theorem isProbabilityMeasure_cayleyClockSourceLaw (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (cayleyClockSourceLaw n lam) := by
  let _ : ∀ _ : CayleyClockLabel n, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  unfold cayleyClockSourceLaw
  infer_instance
/-- Uniform input, a fixed list of targets allowing repeats, and independent common clocks. At
`n = 0`, the input tree law has zero mass. Use the scoped Cayley measurable space from
`BGW.Combinatorics.CayleyPairDistance`. -/
def cayleyInputClockLaw {n k : ℕ} (targets : Fin k → Fin n) (lam : ℝ) :
    Measure (LabelledTree n × (Fin k → Fin n) × (CayleyClockLabel n → ℝ)) :=
  (uniformCayleyLaw n).prod ((Measure.dirac targets).prod
    (cayleyClockSourceLaw n lam))
/-- The joint input, target and clock marginal has the source law, and the history almost surely
follows the same clocks. No such law exists for `k = 0`: almost-sure validity is incompatible
with probability one. Use the scoped Cayley measurable space from
`BGW.Combinatorics.CayleyPairDistance`. -/
def CommonClockLaw {n k : ℕ} (μ : Measure (CommonClockRun n k))
    (targets : Fin k → Fin n) (lam : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧
  μ.map (fun run => (run.input, run.targets, run.clocks)) =
    cayleyInputClockLaw targets lam ∧
  ∀ᵐ run ∂μ, run.Valid
/-- Auxiliary stop by `T` in the current call or in any recursively activated detached call.
Including stops before all actual cuts is the report's second amendment. -/
def AuxiliaryStopBy {n : ℕ} (edgeClock : Sym2 (Fin n) → ℝ)
    (stopClock : Fin n → ℝ) : RawCallHistory n → ℝ → ℝ → Prop :=
  RawCallHistory.rec (motive_1 := fun _ => ℝ → ℝ → Prop)
    (motive_2 := fun _ => Option (ℝ → ℝ → Prop))
    (fun _ _ x s first children child_stops activation T =>
      activation + stopClock x.1 ≤ T ∨ ∃ j : Fin s.q,
        match children j, child_stops j with
        | some _, some child_stop =>
            child_stop (edgeClock s((first.blocks.detachedRoot j).1, (first.attachment j).1)) T
        | _, _ => False)
    Option.none (fun _ stop => some stop)
/-- A call or one of its detached children stops by the horizon. -/
@[simp] theorem auxiliaryStopBy_mk {n : ℕ} {V : Finset (Fin n)} {x : V}
    (targets : List V) (s : OrderedBlockShape V x) (first : FirstCallHistory s)
    (children : Fin s.q → Option (RawCallHistory n))
    (edgeClock : Sym2 (Fin n) → ℝ) (stopClock : Fin n → ℝ) (activation T : ℝ) :
    AuxiliaryStopBy edgeClock stopClock (.mk V targets x s first children) activation T ↔
      activation + stopClock x.1 ≤ T ∨ ∃ j : Fin s.q,
        match children j with
        | none => False
        | some child => AuxiliaryStopBy edgeClock stopClock child
            (edgeClock s((first.blocks.detachedRoot j).1, (first.attachment j).1)) T := by
  change (_ ∨ _) ↔ _
  refine or_congr Iff.rfl (exists_congr fun j => ?_)
  dsimp only
  cases children j <;> rfl

private theorem auxiliaryStopBy_has_stop {n : ℕ} (h : RawCallHistory n)
    (edge : Sym2 (Fin n) → ℝ) (stop : Fin n → ℝ) (T : ℝ) :
    ∀ a, 0 ≤ a → h.Valid → h.ClockedBy edge stop a → AuxiliaryStopBy edge stop h a T →
      ∃ x ∈ h.targets, stop x ≤ T := by
  let P (h : RawCallHistory n) := ∀ a, 0 ≤ a → h.Valid → h.ClockedBy edge stop a →
    AuxiliaryStopBy edge stop h a T → ∃ x ∈ h.targets, stop x ≤ T
  refine RawCallHistory.rec (motive_1 := P) (motive_2 := fun c => c.elim True P)
    ?_ trivial (fun _ ih => ih) h
  intro V marks x s first children ih a ha hv hc hstop
  rw [RawCallHistory.valid_mk] at hv
  rw [RawCallHistory.clockedBy_mk] at hc
  rw [auxiliaryStopBy_mk] at hstop
  rcases hstop with ht | ⟨j, hj⟩
  · have hm : x ∈ marks := List.mem_of_mem_head? (by rw [hv.1]; simp)
    exact ⟨x.val, List.mem_map.mpr ⟨x, hm, rfl⟩, by linarith⟩
  · have hchild := hv.2.2 j
    have hcchild := hc.2 j
    have hind := ih j
    cases he : children j with
    | none => simp [he] at hj
    | some child =>
      simp only [he] at hchild hcchild hind hj
      have hpos : 0 ≤ edge (first.cutEdge j) := ha.trans (hc.1.1 j).le
      obtain ⟨b, hb, hT⟩ := hind _ hpos hchild.2.2.2 hcchild hj
      rw [hchild.2.1] at hb
      exact ⟨b, (List.mem_filter.mp hb).1, hT⟩

private theorem map_clockSource_projection {n k : ℕ} (hn : 1 ≤ n)
    (targets : Fin k → Fin n) {lam : ℝ} (hlam : 0 < lam) :
    (cayleyInputClockLaw targets lam).map Prod.snd =
      (Measure.dirac targets).prod (cayleyClockSourceLaw n lam) := by
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  rw [cayleyInputClockLaw, Measure.map_snd_prod, measure_univ, one_smul]

private theorem commonClockLaw_fixed_marks_clock_marginal {n k : ℕ} (hn : 1 ≤ n)
    {μ : Measure (CommonClockRun n k)} {targets : Fin k → Fin n} {lam : ℝ}
    (hμ : CommonClockLaw μ targets lam) (hlam : 0 < lam) :
    μ.map (fun r => (r.targets, r.clocks)) =
      (Measure.dirac targets).prod (cayleyClockSourceLaw n lam) := by
  have hm : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hp : Measurable (fun r : CommonClockRun n k => (r.input, r.targets, r.clocks)) :=
    hm.fst.prodMk (hm.snd.fst.prodMk hm.snd.snd.snd)
  rw [← show Prod.snd ∘ (fun r : CommonClockRun n k => (r.input, r.targets, r.clocks)) =
    (fun r => (r.targets, r.clocks)) from rfl, ← Measure.map_map measurable_snd hp, hμ.2.1]
  exact map_clockSource_projection hn targets hlam

/-- An early stop requires an original target whose exponential duration is at most the horizon.
The union bound counts repeated marks with their multiplicity. -/
theorem CayleyCutComparisonAux.earlyStopProbability {n k : ℕ} (hn : 1 ≤ n)
    {μ : Measure (CommonClockRun n k)} {targets : Fin k → Fin n} {lam : ℝ}
    (hμ : CommonClockLaw μ targets lam) (hlam : 0 < lam) (T : ℝ) (hT : 0 ≤ T) :
    (μ {r | AuxiliaryStopBy r.edgeClock r.stopClock r.history 0 T}).toReal ≤ k * lam * T := by
  let _ := hμ.1
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  let _ : ∀ _ : CayleyClockLabel n, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let _ := isProbabilityMeasure_expMeasure hlam
  have hm : Measurable (fun r : CommonClockRun n k =>
      (r.input, r.targets, r.history, r.clocks)) := comap_measurable _
  have hpair := hm.snd.fst.prodMk hm.snd.snd.snd
  have hlaw := commonClockLaw_fixed_marks_clock_marginal hn hμ hlam
  have hmark : μ.map CommonClockRun.targets = Measure.dirac targets := by
    change μ.map (Prod.fst ∘ fun r : CommonClockRun n k => (r.targets, r.clocks)) = _
    rw [← Measure.map_map measurable_fst hpair, hlaw, Measure.map_fst_prod, measure_univ, one_smul]
  have hae : ∀ᵐ r ∂μ, r.targets = targets := by
    have hmt : Measurable (@CommonClockRun.targets n k) := hm.snd.fst
    apply (ae_map_iff (μ := μ) hmt.aemeasurable (p := fun m => m = targets)
      (measurableSet_singleton targets)).mp
    rw [hmark]
    exact (ae_dirac_iff (measurableSet_singleton targets)).mpr rfl
  have hc : μ.map CommonClockRun.clocks = cayleyClockSourceLaw n lam := by
    change μ.map (Prod.snd ∘ fun r : CommonClockRun n k => (r.targets, r.clocks)) = _
    rw [← Measure.map_map measurable_snd hpair, hlaw, Measure.map_snd_prod, measure_univ, one_smul]
  let S (i : Fin k) := {r : CommonClockRun n k | r.stopClock (targets i) ≤ T}
  have hS (i : Fin k) : μ (S i) = (expMeasure lam) (Set.Iic T) := by
    let l : CayleyClockLabel n := .inr (targets i)
    unfold S
    change μ ((Function.eval l ∘ CommonClockRun.clocks) ⁻¹' Set.Iic T) = _
    rw [← Measure.map_apply ((measurable_pi_apply l).comp hm.snd.snd.snd) measurableSet_Iic,
      ← Measure.map_map (measurable_pi_apply l) hm.snd.snd.snd, hc]
    exact congrArg (fun m : Measure ℝ => m (Set.Iic T))
      (measurePreserving_eval (fun _ : CayleyClockLabel n => expMeasure lam) l).map_eq
  have hle : μ {r | AuxiliaryStopBy r.edgeClock r.stopClock r.history 0 T} ≤ μ (⋃ i, S i) := by
    apply measure_mono_ae
    filter_upwards [hμ.2.2, hae] with r hr hmarks hstop
    obtain ⟨x, hx, hT⟩ := auxiliaryStopBy_has_stop r.history r.edgeClock r.stopClock T 0
      le_rfl hr.2.2.1 hr.2.2.2.2.2.2 hstop
    rw [hr.2.2.2.2.1, hmarks, canonicalTargets, List.mem_eraseDups, List.mem_ofFn] at hx
    obtain ⟨i, hi⟩ := hx
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change r.stopClock (targets i) ≤ T
    exact hi.symm ▸ hT
  have hmass : (expMeasure lam) (Set.Iic T) = ENNReal.ofReal (1 - Real.exp (-(lam * T))) := by
    rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      expMeasure_Ioi_of_nonneg hlam hT, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
    exact (Real.exp_pos _).le
  have hb : (μ {r | AuxiliaryStopBy r.edgeClock r.stopClock r.history 0 T}).toReal ≤
      k * (1 - Real.exp (-(lam * T))) := by
    have hu := hle.trans (measure_iUnion_le S)
    rw [tsum_fintype] at hu
    simp only [hS, hmass, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hu
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      ENNReal.ofReal_ne_top) hu).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam.le hT)))
  calc
    _ ≤ k * (1 - Real.exp (-(lam * T))) := hb
    _ ≤ k * (lam * T) := mul_le_mul_of_nonneg_left (by
      have h := Real.add_one_le_exp (-(lam * T))
      linarith) (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

end

end BGW.Fragmentation
