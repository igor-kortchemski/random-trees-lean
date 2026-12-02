/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.CayleyCutComparisonAuxGraph
public import BGW.Fragmentation.CayleyCutComparisonAuxRace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import BGW.Fragmentation.CayleyCutComparisonAuxMeasure

/-!
# Late cuts on a fixed tree

Each edge is indexed by the endpoint farther from the root. It counts as a late cut if its
clock is late and is the first clock along the path from the root to that endpoint.
-/

namespace BGW.Fragmentation.CayleyCutComparisonAux

open SimpleGraph MeasureTheory ProbabilityTheory BGW.Probability Set
open scoped ENNReal

/-- Absence of an earlier separation is equivalent to a lower bound at every path edge. -/
public theorem noEarlierSeparation_iff {α : Type*} {G : SimpleGraph α} (hG : G.IsTree)
    (a b : α) (τ : Sym2 α → ℝ) (t : ℝ) :
    (∀ before < t, ¬∃ u v, G.Adj u v ∧
      (G.dist a u + G.dist u b = G.dist a b) ∧
      (G.dist a v + G.dist v b = G.dist a b) ∧ τ s(u, v) ≤ before) ↔
      ∀ e ∈ (treePath hG a b).val.edges, t ≤ τ e := by
  constructor
  · intro hn e he
    induction e using Sym2.ind with
    | h u v =>
      obtain ⟨hadj, hu, hv⟩ := (mem_treePathEdges_iff hG).mp he
      exact le_of_not_gt fun h => hn _ h ⟨u, v, hadj, hu, hv, le_rfl⟩
  · intro hn before hb hsep
    obtain ⟨u, v, hadj, hu, hv, hclock⟩ := hsep
    exact (not_lt_of_ge ((hn _ ((mem_treePathEdges_iff hG).mpr ⟨hadj, hu, hv⟩)).trans
      hclock)) hb

/-- The cut at the parent edge is late and every other clock on the same path is at least as
late; ties are allowed. -/
@[expose] public noncomputable def lateVertexEvent {α : Type*} {G : SimpleGraph α}
    (hG : G.IsTree) (a : α) (τ : Sym2 α → ℝ) (T : ℝ) (v : {x : α // x ≠ a}) : Prop :=
  let clock := τ (rootedEdgeEquiv hG a v).val
  T < clock ∧ ∀ e ∈ (treePath hG a v.val).val.edges, clock ≤ τ e

/-- The path test on both endpoints totals the same events as the rooted path test. -/
public theorem card_lateEdges {α : Type*} [LinearOrder α] {G : SimpleGraph α}
    (hG : G.IsTree) (a : α) (τ : Sym2 α → ℝ) (T : ℝ) :
    Nat.card {e : α × α //
      let t := τ s(e.1, e.2)
      (e.1 < e.2 ∧ G.Adj e.1 e.2) ∧ T < t ∧
      (∀ l ∈ (treePath hG a e.1).val.edges, t ≤ τ l) ∧
      (∀ l ∈ (treePath hG a e.2).val.edges, t ≤ τ l)} =
    Nat.card {v : {x : α // x ≠ a} // lateVertexEvent hG a τ T v} := by
  let p (e : α × α) := e.1 < e.2 ∧ G.Adj e.1 e.2
  let q (e : α × α) :=
    let t := τ s(e.1, e.2)
    T < t ∧ (∀ l ∈ (treePath hG a e.1).val.edges, t ≤ τ l) ∧
      (∀ l ∈ (treePath hG a e.2).val.edges, t ≤ τ l)
  have he (v : {x : α // x ≠ a}) :
      q ((increasingEdgeEquiv G).symm (rootedEdgeEquiv hG a v)).val ↔
      lateVertexEvent hG a τ T v := by
    let z := (increasingEdgeEquiv G).symm (rootedEdgeEquiv hG a v)
    let w := (treePath hG a v.val).val.penultimate
    have hex := congrArg Subtype.val ((increasingEdgeEquiv G).apply_symm_apply
      (rootedEdgeEquiv hG a v))
    rw [increasingEdgeEquiv_val, rootedEdgeEquiv_val] at hex
    change s(z.val.1, z.val.2) = s(w, v.val) at hex
    have hs := parent_pathEdges_subset hG v.property.symm
    change (T < τ s(z.val.1, z.val.2) ∧
        (∀ l ∈ (treePath hG a z.val.1).val.edges, τ s(z.val.1, z.val.2) ≤ τ l) ∧
        (∀ l ∈ (treePath hG a z.val.2).val.edges, τ s(z.val.1, z.val.2) ≤ τ l)) ↔
      (T < τ (rootedEdgeEquiv hG a v).val ∧
        ∀ l ∈ (treePath hG a v.val).val.edges, τ (rootedEdgeEquiv hG a v).val ≤ τ l)
    rw [rootedEdgeEquiv_val, hex]
    rcases Sym2.eq_iff.mp hex with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact and_congr_right (fun _ => ⟨And.right, fun hv => ⟨fun _ h => hv _ (hs h), hv⟩⟩)
    · rw [h₁, h₂]
      exact and_congr_right (fun _ => ⟨And.left, fun hv => ⟨hv, fun _ h => hv _ (hs h)⟩⟩)
  let e := (rootedEdgeEquiv hG a).trans (increasingEdgeEquiv G).symm
  have ef := e.subtypeEquiv (p := lateVertexEvent hG a τ T)
    (q := fun z : Subtype p => q z.val) (fun v => by
      change lateVertexEvent hG a τ T v ↔ q ((increasingEdgeEquiv G).symm
        (rootedEdgeEquiv hG a v)).val
      exact (he v).symm)
  exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).symm.trans ef.symm)

/-- Measurability of a single late winner in a prescribed tree path. -/
public theorem measurable_lateVertexEvent {α ι : Type*} [Fintype α] {G : SimpleGraph α}
    (hG : G.IsTree) (a : α) (f : Sym2 α → ι) (T : ℝ) (v : {x : α // x ≠ a}) :
    Measurable (fun t : ι → ℝ => lateVertexEvent hG a (t ∘ f) T v) := by
  have h := measurable_pi_apply (X := fun _ : ι => ℝ) (f (rootedEdgeEquiv hG a v).val)
  exact (measurable_const.lt h).and (Measurable.forall fun e => measurable_const.imp
    (h.le' (measurable_pi_apply (f e))))

/-- Conditional on the fixed tree, the path rate is its distance times the edge rate. -/
public theorem measure_lateVertexEvent {α ι : Type*} [Fintype ι]
    {G : SimpleGraph α} (hG : G.IsTree) (a : α) (f : Sym2 α ↪ ι) (v : {x : α // x ≠ a})
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    (Measure.pi (fun _ : ι => expMeasure lam)) {t | lateVertexEvent hG a (t ∘ f) T v} =
      ENNReal.ofReal (Real.exp (-((G.dist a v.val : ℝ) * lam * T)) / G.dist a v.val) := by
  classical
  let Q := (treePath hG a v.val).val.edges.toFinset.map f
  let e := (rootedEdgeEquiv hG a v).val
  have he : e ∈ (treePath hG a v.val).val.edges := by
    change (rootedEdgeEquiv hG a v).val ∈ _
    rw [rootedEdgeEquiv_val]
    exact Walk.mk_penultimate_end_mem_edges (Walk.not_nil_of_ne v.property.symm)
  let w : Q := ⟨f e, Finset.mem_map.mpr ⟨e, List.mem_toFinset.mpr he, rfl⟩⟩
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : {i : ι // i ∉ Q}, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let _ : ∀ _ : ι, SigmaFinite (expMeasure lam) := fun _ => inferInstance
  let _ : Fintype (↥Q) := Subtype.fintype (fun i => i ∈ Q)
  let F : (ι → ℝ) → (Q → ℝ) := fun t j => t j.val
  have hF : MeasurePreserving F (Measure.pi (fun _ : ι => expMeasure lam))
      (Measure.pi (fun _ : Q => expMeasure lam)) :=
    measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd
      (fun _ : ι => expMeasure lam) (fun i => i ∈ Q))
  let S : Set (Q → ℝ) := {t | T < t w ∧ ∀ j, t w ≤ t j}
  have hS : MeasurableSet S := by
    apply Measurable.setOf
    exact (measurable_const.lt (measurable_pi_apply w)).and
      (Measurable.forall fun j => (measurable_pi_apply w).le' (measurable_pi_apply j))
  have hpre : {t : ι → ℝ | lateVertexEvent hG a (t ∘ f) T v} = F ⁻¹' S := by
    ext t
    change (T < t (f e) ∧ ∀ l ∈ (treePath hG a v.val).val.edges, t (f e) ≤ t (f l)) ↔
      (T < t (f e) ∧ ∀ l : Q, t (f e) ≤ t l.val)
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro h ⟨i, hi⟩
      change i ∈ (treePath hG a v.val).val.edges.toFinset.map f at hi
      obtain ⟨l, hl, hl_eq⟩ := Finset.mem_map.mp hi
      change t (f e) ≤ t i
      rw [← hl_eq]
      exact h l (List.mem_toFinset.mp hl)
    · intro h l hl
      exact h ⟨f l, Finset.mem_map.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩⟩
  rw [hpre, ← Measure.map_apply hF.measurable hS, hF.map_eq]
  change (Measure.pi (fun _ : Q => expMeasure lam)) {t | T < t w ∧ ∀ j, t w ≤ t j} = _
  rw [measure_lateWinner w hlam hT]
  have hc : Fintype.card Q = G.dist a v.val := by
    rw [Fintype.card_coe, Finset.card_map, treePath_card_edges]
  rw [hc]

/-- The number of late winning parent edges of the vertices other than the root. -/
@[expose] public noncomputable def rootedLateCount {α : Type*} {G : SimpleGraph α}
    (hG : G.IsTree) (a : α) (τ : Sym2 α → ℝ) (T : ℝ) : ℕ :=
  Nat.card {v : {x : α // x ≠ a} // lateVertexEvent hG a τ T v}

/-- The earlier-separation rule counts precisely the late winning parent edges. -/
public theorem card_late_from_separation {α : Type*} [LinearOrder α]
    {G : SimpleGraph α} (hG : G.IsTree) (a : α) (τ : Sym2 α → ℝ) (T : ℝ) :
    let sep (b : α) (before : ℝ) := ∃ u v, G.Adj u v ∧
      (G.dist a u + G.dist u b = G.dist a b) ∧
      (G.dist a v + G.dist v b = G.dist a b) ∧ τ s(u, v) ≤ before
    Nat.card {e : α × α //
      let t := τ s(e.1, e.2)
      e.1 < e.2 ∧ G.Adj e.1 e.2 ∧ T < t ∧
        ∀ before < t, ¬sep e.1 before ∧ ¬sep e.2 before} = rootedLateCount hG a τ T := by
  dsimp only
  unfold rootedLateCount
  rw [← card_lateEdges hG a τ T]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
  simp only [and_assoc, forall_and, noEarlierSeparation_iff hG a]

/-- On one tree, the mean count is the sum of the path race probabilities. -/
public theorem integral_rootedLateCount {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {G : SimpleGraph α} (hG : G.IsTree) (a : α) (f : Sym2 α ↪ ι)
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    (∫ t, (rootedLateCount hG a (t ∘ f) T : ℝ) ∂Measure.pi (fun _ : ι => expMeasure lam)) =
      ∑ v : {x : α // x ≠ a},
        Real.exp (-((G.dist a v.val : ℝ) * lam * T)) / G.dist a v.val := by
  classical
  let μ : Measure (ι → ℝ) := Measure.pi fun _ => expMeasure lam
  let _ : ∀ _ : ι, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let S (v : {x : α // x ≠ a}) : Set (ι → ℝ) := {t | lateVertexEvent hG a (t ∘ f) T v}
  have hS (v : {x : α // x ≠ a}) : MeasurableSet (S v) :=
    (measurable_lateVertexEvent hG a f T v).setOf
  have he (t : ι → ℝ) : (rootedLateCount hG a (t ∘ f) T : ℝ) =
      ∑ v, (S v).indicator (fun _ => (1 : ℝ)) t := by
    unfold rootedLateCount
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : t ∈ S v
    · have hp : lateVertexEvent hG a (t ∘ f) T v := h
      simp [hp, h]
    · have hp : ¬lateVertexEvent hG a (t ∘ f) T v := h
      simp [hp, h]
  change (∫ t, (rootedLateCount hG a (t ∘ f) T : ℝ) ∂μ) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun v _ => (integrable_const _).indicator (hS v))]
  apply Finset.sum_congr rfl
  intro v _
  change (∫ t, (S v).indicator (1 : (ι → ℝ) → ℝ) t ∂μ) = _
  rw [integral_indicator_one (hS v), Measure.real_def]
  rw [show μ (S v) = _ from measure_lateVertexEvent hG a f v hlam hT,
    ENNReal.toReal_ofReal (by positivity)]

/-- Late counts are measurable jointly in the discrete data and the clock vector. -/
public theorem measurable_rootedLateCount {α ι A B : Type*} [Fintype α]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    (tree : A → {G : SimpleGraph α // G.IsTree}) (root : B → α)
    (f : Sym2 α → ι) (T : ℝ) :
    Measurable (fun z : A × B × (ι → ℝ) =>
      (rootedLateCount (tree z.1).property (root z.2.1) (z.2.2 ∘ f) T : ℝ)) := by
  classical
  let g (z : (A × B) × (ι → ℝ)) :=
    (rootedLateCount (tree z.1.1).property (root z.1.2) (z.2 ∘ f) T : ℝ)
  have hg : Measurable g := by
    refine measurable_of_countable_sections g fun ab => ?_
    have hm : Measurable (fun t : ι → ℝ =>
        rootedLateCount (tree ab.1).property (root ab.2) (t ∘ f) T) :=
      measurable_natCard _ (measurable_lateVertexEvent (tree ab.1).property (root ab.2) f T)
    exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hm
  let m (z : A × B × (ι → ℝ)) := ((z.1, z.2.1), z.2.2)
  have hm : Measurable m :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  change Measurable (g ∘ m)
  exact hg.comp hm

/-- Integrate the late count under a fixed target and independent input and clocks. -/
public theorem integral_rootedLateCount_prod {α ι A B : Type*}
    [Fintype α] [DecidableEq α] [Fintype ι]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Countable B]
    (μ : Measure A) [IsFiniteMeasure μ] (tree : A → {G : SimpleGraph α // G.IsTree})
    (root : B → α) (target : B) (f : Sym2 α ↪ ι) {lam T : ℝ}
    (hlam : 0 < lam) (hT : 0 ≤ T) :
    (∫ z, (rootedLateCount (tree z.1).property (root z.2.1) (z.2.2 ∘ f) T : ℝ) ∂
      μ.prod ((Measure.dirac target).prod (Measure.pi (fun _ : ι => expMeasure lam)))) =
      ∫ a, ∑ v : {x : α // x ≠ root target},
        Real.exp (-(((tree a).val.dist (root target) v.val : ℝ) * lam * T)) /
        (tree a).val.dist (root target) v.val ∂μ := by
  classical
  let _ : ∀ _ : ι, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let ν : Measure (ι → ℝ) := Measure.pi fun _ => expMeasure lam
  let g (z : A × B × (ι → ℝ)) :=
    (rootedLateCount (tree z.1).property (root z.2.1) (z.2.2 ∘ f) T : ℝ)
  have hg : Measurable g := measurable_rootedLateCount tree root f T
  have hb (z : A × B × (ι → ℝ)) : ‖g z‖ ≤ (Fintype.card α : ℝ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast (Nat.card_le_card_of_injective (fun v => v.val.val)
      (Subtype.val_injective.comp Subtype.val_injective) :
        rootedLateCount (tree z.1).property (root z.2.1) (z.2.2 ∘ f) T ≤ Nat.card α)
  change (∫ z, g z ∂μ.prod ((Measure.dirac target).prod ν)) = _
  rw [integral_prod g ((integrable_const _).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall hb))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have ha : Measurable (fun z : B × (ι → ℝ) => g (a, z)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  change (∫ z, g (a, z) ∂(Measure.dirac target).prod ν) = _
  rw [integral_prod _ ((integrable_const _).mono' ha.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => hb (a, z))), integral_dirac]
  exact integral_rootedLateCount (tree a).property (root target) f hlam hT

/-- The expected sum over other vertices is their number times a common pair mean. -/
public theorem integral_sum_of_pair_laws {A α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : Measure A) [IsFiniteMeasure μ] (D : A → α → ℕ) (F : ℕ → ℝ) (a b : α)
    (h : ∀ v, v ≠ a → μ.map (fun x => D x v) = μ.map (fun x => D x b)) :
    (∫ x, ∑ v : {v : α // v ≠ a}, F (D x v.val) ∂μ) =
      (((Fintype.card α - 1 : ℕ) : ℝ)) * ∫ x, F (D x b) ∂μ := by
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ = ∑ _v : {v : α // v ≠ a}, ∫ x, F (D x b) ∂μ := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have hv := congrArg (fun ν : Measure ℕ => ∫ d, F d ∂ν) (h v.val v.property)
      rw [integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
        integral_map (measurable_of_countable _).aemeasurable
          (measurable_of_countable _).aestronglyMeasurable] at hv
      exact hv
    _ = _ := by simp [Fintype.card_subtype_compl, nsmul_eq_mul]

/-- At the comparison rate the unscaled path probability equals the normalized inverse term. -/
public theorem raceWeight_eq_scaled {s : ℝ} (hs : 0 < s) (d : ℕ) (T : ℝ) :
    Real.exp (-((d : ℝ) * (1 / s) * T)) / d =
      (Real.exp (-T * ((d : ℝ) / s)) * ((d : ℝ) / s)⁻¹) / s := by
  have he : -((d : ℝ) * (1 / s) * T) = -T * ((d : ℝ) / s) := by ring
  rw [he, inv_div]
  by_cases hd : d = 0
  · simp [hd]
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    field_simp [hd', hs.ne']

/-- The probability that the path survives through the horizon is its exponential tail. -/
public theorem measure_pathSurvives {α ι : Type*} [DecidableEq α] [Fintype ι]
    {G : SimpleGraph α} (hG : G.IsTree) (a b : α) (f : Sym2 α ↪ ι)
    {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    (Measure.pi (fun _ : ι => expMeasure lam))
        {c | ∀ e ∈ (treePath hG a b).val.edges, T < c (f e)} =
      ENNReal.ofReal (Real.exp (-((G.dist a b : ℝ) * lam * T))) := by
  let hprob : ∀ _ : ι, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let Q := (treePath hG a b).val.edges.toFinset.map f
  have he : {c : ι → ℝ | ∀ e ∈ (treePath hG a b).val.edges, T < c (f e)} =
      (Q : Set ι).pi (fun _ => Ioi T) := by
    ext c
    simp [Q, Set.mem_pi]
  have hp := @Measure.pi_pi_finset ι (fun _ => ℝ) _ _ (fun _ => expMeasure lam)
    hprob (fun _ => Ioi T) Q
  rw [he, hp]
  simp only [expMeasure_Ioi_of_nonneg hlam hT, Finset.prod_const]
  rw [show Q.card = G.dist a b from (Finset.card_map f).trans (treePath_card_edges hG a b),
    ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Average the path-survival probability under the tree law, with an independent mark field. -/
public theorem measure_pathSurvives_prod {α ι A B : Type*} [DecidableEq α] [Fintype ι]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (tree : A → {G : SimpleGraph α // G.IsTree})
    (a b : α) (f : Sym2 α ↪ ι) {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    ((μ.prod (ν.prod (Measure.pi (fun _ : ι => expMeasure lam))))
      {z | ∀ e ∈ (treePath (tree z.1).property a b).val.edges, T < z.2.2 (f e)}).toReal =
      ∫ x, Real.exp (-(((tree x).val.dist a b : ℝ) * lam * T)) ∂μ := by
  let _ : ∀ _ : ι, IsProbabilityMeasure (expMeasure lam) :=
    fun _ => isProbabilityMeasure_expMeasure hlam
  let clocks : Measure (ι → ℝ) := Measure.pi fun _ => expMeasure lam
  let E (x : A) := {c : ι → ℝ | ∀ e ∈ (treePath (tree x).property a b).val.edges, T < c (f e)}
  have hE (x : A) : MeasurableSet (E x) := by
    let es := (treePath (tree x).property a b).val.edges.toFinset
    have h : E x = ⋂ e : es, (Function.eval (f e.val)) ⁻¹' Ioi T := by
      ext c
      simp [E, es]
    rw [h]
    exact MeasurableSet.iInter fun e => (measurable_pi_apply (f e.val)) measurableSet_Ioi
  let g (x : A) := Real.exp (-(((tree x).val.dist a b : ℝ) * lam * T))
  have hg : Measurable g := measurable_of_countable _
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by simp only [neg_nonpos]; positivity))
  let S : Set (A × B × (ι → ℝ)) := {z | z.2.2 ∈ E z.1}
  have hS : MeasurableSet S := (measurable_of_countable_sections
    (fun z : A × B × (ι → ℝ) => z.2.2 ∈ E z.1) (fun x =>
      measurableSet_setOfPred.mp ((hE x).preimage measurable_snd))).setOf
  have hsec (x : A) : (ν.prod clocks) (Prod.mk x ⁻¹' S) = ENNReal.ofReal (g x) := by
    rw [show Prod.mk x ⁻¹' S = (Set.univ : Set B) ×ˢ E x by ext; simp [S],
      Measure.prod_prod, measure_univ, one_mul]
    exact measure_pathSurvives (tree x).property a b f hlam hT
  change ((μ.prod (ν.prod clocks)) S).toReal = ∫ x, g x ∂μ
  rw [Measure.prod_apply hS]
  simp_rw [hsec]
  have hpos : 0 ≤ᵐ[μ] g := Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hgi hpos,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hpos)]

end BGW.Fragmentation.CayleyCutComparisonAux
