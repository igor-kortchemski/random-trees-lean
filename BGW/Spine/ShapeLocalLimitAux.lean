/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Spine.PointedShape
public import BGW.Spine.EdgeMarkLocalLimit
import BGW.LocallyFinite.GenerationField
public import BGW.LocallyFinite.SizeConditioning
public import BGW.Spine.Construction
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Whole-space weak limit of uniformly edge-ordered Poisson shapes

Both pointed laws are pushforwards of raw marked-tree laws through `pointedShape`. After setting
the root and absent raw coordinates to zero, the raw laws converge weakly on the raw marked-tree
space: finite truncation cylinders with finitely many open label windows of null frontier form a
π-system containing arbitrarily small neighbourhoods, and on each of them convergence is the
size-conditioned marked local limit. Continuity of `pointedShape` transfers the limit.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Set
open BGW BGW.LocallyFinite
open scoped ENNReal NNReal

namespace BGW.Spine

/-! ### Deterministic helpers -/

/-- Equal truncations have equal offspring below their depth. -/
private theorem val_eq_of_truncate_eq {k : ℕ} {T S : Tree} (h : truncate k T = truncate k S)
    {v : Address} (hv : v.length < k) : T.val v = S.val v := by
  induction k generalizing T S v with
  | zero => exact absurd hv (Nat.not_lt_zero _)
  | succ k ih =>
    have hd : degree T = degree S := by
      have hr := congrArg PlaneTree.rootDegree h
      simpa [truncate, PlaneTree.rootDegree] using hr
    cases v with
    | nil => exact hd
    | cons j w =>
      have hw : w.length < k := by simpa using hv
      by_cases hj : 1 ≤ j ∧ j ≤ degree T
      · have hc := congrArg (fun u : PlaneTree => u.children[j - 1]?) h
        have hj' : j - 1 < degree T := by omega
        have hjS : j - 1 < degree S := by omega
        have hjj : j - 1 + 1 = j := by omega
        simp only [truncate, PlaneTree.children_node, List.getElem?_ofFn, hj', hjS,
          Option.some.injEq, dite_true, hjj] at hc
        exact ih hc hw
      · have hjS : ¬(1 ≤ j ∧ j ≤ degree S) := by rwa [← hd]
        have h1 := T.property.zero_of_absent_child [] j hj w
        have h2 := S.property.zero_of_absent_child [] j hjS w
        simp only [List.nil_append] at h1 h2
        rw [h1, h2]

/-- Truncation only depends on the offspring below its depth. -/
private theorem truncate_congr {k : ℕ} {T S : Tree}
    (h : ∀ v : Address, v.length < k → T.val v = S.val v) : truncate k T = truncate k S := by
  induction k generalizing T S with
  | zero => rfl
  | succ k ih =>
    have hd : degree T = degree S := h [] (by simp)
    have hc : ∀ j, truncate k (child T j) = truncate k (child S j) := fun j =>
      ih fun v hv => h (j :: v) (by simp; omega)
    simp only [truncate]
    congr 1
    apply List.ext_getElem (by simp [hd])
    intro i h1 h2
    simp only [List.getElem_ofFn]
    exact hc _

/-- A truncation determines all shallower truncations. -/
private theorem truncate_eq_of_le {k K : ℕ} {T S : Tree} (h : truncate K T = truncate K S)
    (hk : k ≤ K) : truncate k T = truncate k S :=
  truncate_congr fun _ hv => val_eq_of_truncate_eq h (by omega)

private theorem positiveAddress_injective : Function.Injective PlaneTree.positiveAddress :=
  List.map_injective_iff.mpr Nat.succ_injective

/-! ### Clean raw marks -/

/-- Set every root and absent raw coordinate to zero. -/
private def cleanMarks (x : EdgeMarkedTree ℝ) : EdgeMarkedTree ℝ :=
  open scoped Classical in
  (x.1, fun u => if Present x.1 u ∧ u ≠ [] then x.2 u else 0)

private theorem measurable_cleanMarks : Measurable cleanMarks := by
  classical
  apply Measurable.prodMk measurable_fst
  refine measurable_pi_iff.mpr fun u => Measurable.ite ?_
    ((measurable_pi_iff.mp measurable_id u).comp measurable_snd) measurable_const
  change MeasurableSet ((Prod.fst ⁻¹' {T : Tree | Present T u}) ∩ {_x | u ≠ []})
  exact ((BGW.LocallyFinite.measurableSet_present u).preimage measurable_fst).inter
    (MeasurableSet.const _)

private theorem pointedShape_cleanMarks (x : EdgeMarkedTree ℝ) :
    pointedShape (cleanMarks x) = pointedShape x := by
  classical
  apply (pointedShape_eq_iff _ _).mpr
  refine ⟨Equiv.refl _, ⟨rfl, fun _ _ => Iff.rfl⟩, fun u hu hne => ?_⟩
  change (if Present x.1 u ∧ u ≠ [] then x.2 u else 0) = x.2 u
  rw [ite_eq_left ⟨hu, hne⟩]

/-- Extend a genuine-edge vector of `t` by zero to all raw addresses. -/
private def extendVec (t : PlaneTree) (v : Fin (t.size - 1) → ℝ) (u : Address) : ℝ :=
  open scoped Classical in
  if h : ∃ i, PlaneTree.positiveAddress (nonRootDfsAddress t i) = u then v h.choose else 0

private theorem continuous_extendVec (t : PlaneTree) (u : Address) :
    Continuous fun v : Fin (t.size - 1) → ℝ => extendVec t v u := by
  classical
  unfold extendVec
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- A finite truncation cylinder with finitely many label windows. -/
private def rawCyl (k : ℕ) (t : PlaneTree) (F : Finset Address) (I : Address → Set ℝ) :
    Set (EdgeMarkedTree ℝ) :=
  {x | truncate k x.1 = t ∧ ∀ u ∈ F, x.2 u ∈ I u}

/-- The genuine-edge vector event corresponding to a cylinder after cleaning. -/
private def rawCylVec (t : PlaneTree) (F : Finset Address) (I : Address → Set ℝ) :
    Set (Fin (t.size - 1) → ℝ) :=
  {v | ∀ u ∈ F, extendVec t v u ∈ I u}

/-- On a fixed truncation, cleaned shallow coordinates are the zero extension of the
genuine-edge vector. -/
private theorem cleanMarks_snd_eq_extendVec {k : ℕ} {t : PlaneTree} {x : EdgeMarkedTree ℝ}
    (htr : truncate k x.1 = t) {u : Address} (hu : u.length ≤ k) :
    (cleanMarks x).2 u = extendVec t (edgeMarkVector t x.2) u := by
  classical
  subst htr
  change (if Present x.1 u ∧ u ≠ [] then x.2 u else 0) = _
  unfold extendVec
  by_cases hp : Present x.1 u ∧ u ≠ []
  · rw [ite_eq_left hp]
    have hpos := pointed_positiveAddress_map_pred_of_present hp.1
    have hv : (truncate k x.1).IsVertex (u.map Nat.pred) := by
      exact (pointed_isVertex_truncate_iff x.1 k _).mpr
        ⟨by rw [hpos]; exact hp.1, by simpa using hu⟩
    let i := pointedPlaneIndexOfVertex ⟨u.map Nat.pred, hv⟩ (by simpa using hp.2)
    have hi := nonRootDfsAddress_pointedPlaneIndexOfVertex
      (⟨u.map Nat.pred, hv⟩ : (truncate k x.1).Vertex) (by simpa using hp.2)
    have hex : ∃ i, PlaneTree.positiveAddress (nonRootDfsAddress (truncate k x.1) i) = u :=
      ⟨i, by rw [hi, hpos]⟩
    rw [dite_eq_left hex]
    change x.2 u = x.2 (PlaneTree.positiveAddress (nonRootDfsAddress _ hex.choose))
    rw [hex.choose_spec]
  · rw [ite_eq_right hp]
    have hex : ¬∃ i, PlaneTree.positiveAddress (nonRootDfsAddress (truncate k x.1) i) = u := by
      rintro ⟨i, rfl⟩
      apply hp
      refine ⟨?_, by simpa [PlaneTree.positiveAddress] using nonRootDfsAddress_ne_nil _ i⟩
      have hv := nonRootDfsAddress_isVertex _ i
      exact ((pointed_isVertex_truncate_iff x.1 k _).mp hv).1
    rw [dite_eq_right hex]

/-- After cleaning, a shallow cylinder is a genuine-edge vector event of its fixed truncation. -/
private theorem cleanMarks_mem_rawCyl_iff {k : ℕ} {t : PlaneTree} {F : Finset Address}
    {I : Address → Set ℝ} (hF : ∀ u ∈ F, u.length ≤ k) (x : EdgeMarkedTree ℝ) :
    cleanMarks x ∈ rawCyl k t F I ↔
      truncate k x.1 = t ∧ edgeMarkVector t x.2 ∈ rawCylVec t F I := by
  constructor
  · rintro ⟨htr, hI⟩
    refine ⟨htr, fun u hu => ?_⟩
    rw [← cleanMarks_snd_eq_extendVec (x := x) htr (hF u hu)]
    exact hI u hu
  · rintro ⟨htr, hI⟩
    refine ⟨htr, fun u hu => ?_⟩
    rw [cleanMarks_snd_eq_extendVec htr (hF u hu)]
    exact hI u hu

private theorem isOpen_rawCylVec {t : PlaneTree} {F : Finset Address} {I : Address → Set ℝ}
    (hI : ∀ u ∈ F, IsOpen (I u)) : IsOpen (rawCylVec t F I) := by
  have he : rawCylVec t F I = ⋂ u ∈ F, (fun v => extendVec t v u) ⁻¹' I u := by
    ext v
    simp [rawCylVec]
  rw [he]
  exact isOpen_biInter_finset fun u hu => (hI u hu).preimage (continuous_extendVec t u)

/-- The frontier of a genuine-edge window event lies in finitely many coordinate frontiers. -/
private theorem frontier_rawCylVec_subset {t : PlaneTree} {F : Finset Address}
    {I : Address → Set ℝ} (hI : ∀ u ∈ F, IsOpen (I u)) :
    frontier (rawCylVec t F I) ⊆
      ⋃ u ∈ F, ⋃ i : Fin (t.size - 1), (fun v => v i) ⁻¹' frontier (I u) := by
  classical
  intro v hv
  have hopen := isOpen_rawCylVec (t := t) hI
  rw [frontier, hopen.interior_eq] at hv
  obtain ⟨hcl, hnot⟩ := hv
  have hne : (rawCylVec t F I).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  obtain ⟨w, hw⟩ := hne
  simp only [rawCylVec, mem_ofPred_eq, not_forall] at hnot
  obtain ⟨u, hu, hvu⟩ := hnot
  have hclu : extendVec t v u ∈ closure (I u) :=
    map_mem_closure (f := fun z => extendVec t z u) (continuous_extendVec t u) hcl
      fun z hz => hz u hu
  by_cases hex : ∃ i, PlaneTree.positiveAddress (nonRootDfsAddress t i) = u
  · refine mem_iUnion₂.mpr ⟨u, hu, mem_iUnion.mpr ⟨hex.choose, ?_⟩⟩
    have hval : extendVec t v u = v hex.choose := by
      unfold extendVec
      rw [dite_eq_left hex]
    rw [hval] at hclu hvu
    change v hex.choose ∈ frontier (I u)
    rw [frontier, (hI u hu).interior_eq]
    exact ⟨hclu, hvu⟩
  · exfalso
    have h0 : ∀ z, extendVec t z u = 0 := by
      intro z
      unfold extendVec
      rw [dite_eq_right hex]
    apply hvu
    rw [h0]
    have := hw u hu
    rwa [h0] at this

/-! ### The π-system of raw cylinders -/

/-- Shallow truncation cylinders with open label windows of null uniform frontier. -/
private def rawCylinders : Set (Set (EdgeMarkedTree ℝ)) :=
  {s | ∃ (k : ℕ) (t : PlaneTree) (F : Finset Address) (I : Address → Set ℝ),
    (∀ u ∈ F, u.length ≤ k ∧ IsOpen (I u) ∧ unitMarkLaw.toMeasure (frontier (I u)) = 0) ∧
      s = rawCyl k t F I}

private theorem isOpen_rawCyl {k : ℕ} {t : PlaneTree} {F : Finset Address}
    {I : Address → Set ℝ} (hI : ∀ u ∈ F, IsOpen (I u)) : IsOpen (rawCyl k t F I) := by
  have he : rawCyl k t F I =
      (Prod.fst ⁻¹' {T : Tree | truncate k T = t}) ∩
        ⋂ u ∈ F, (fun x : EdgeMarkedTree ℝ => x.2 u) ⁻¹' I u := by
    ext x
    simp [rawCyl]
  rw [he]
  exact ((pointed_isOpen_truncate_eq k t).preimage continuous_fst).inter
    (isOpen_biInter_finset fun u hu =>
      (hI u hu).preimage ((continuous_apply u).comp continuous_snd))

private theorem isPiSystem_rawCylinders : IsPiSystem rawCylinders := by
  classical
  rintro _ ⟨k₁, t₁, F₁, I₁, h₁, rfl⟩ _ ⟨k₂, t₂, F₂, I₂, h₂, rfl⟩ ⟨z, hz₁, hz₂⟩
  let K := max k₁ k₂
  let I : Address → Set ℝ := fun u =>
    (if u ∈ F₁ then I₁ u else univ) ∩ (if u ∈ F₂ then I₂ u else univ)
  refine ⟨K, truncate K z.1, F₁ ∪ F₂, I, ?_, ?_⟩
  · intro u hu
    have hfr₁ : unitMarkLaw.toMeasure (frontier (if u ∈ F₁ then I₁ u else univ)) = 0 := by
      split_ifs with h
      · exact (h₁ u h).2.2
      · simp
    have hfr₂ : unitMarkLaw.toMeasure (frontier (if u ∈ F₂ then I₂ u else univ)) = 0 := by
      split_ifs with h
      · exact (h₂ u h).2.2
      · simp
    have ho₁ : IsOpen (if u ∈ F₁ then I₁ u else univ) := by
      split_ifs with h
      · exact (h₁ u h).2.1
      · exact isOpen_univ
    have ho₂ : IsOpen (if u ∈ F₂ then I₂ u else univ) := by
      split_ifs with h
      · exact (h₂ u h).2.1
      · exact isOpen_univ
    refine ⟨?_, ho₁.inter ho₂, measure_mono_null (frontier_inter_subset _ _)
      (measure_union_null (measure_mono_null inter_subset_left hfr₁)
        (measure_mono_null inter_subset_right hfr₂))⟩
    rcases Finset.mem_union.mp hu with hu | hu
    · exact ((h₁ u hu).1).trans (le_max_left _ _)
    · exact ((h₂ u hu).1).trans (le_max_right _ _)
  · ext y
    constructor
    · rintro ⟨⟨hy₁, hm₁⟩, hy₂, hm₂⟩
      refine ⟨?_, fun u hu => ⟨?_, ?_⟩⟩
      · rcases le_total k₁ k₂ with h | h
        · rw [show K = k₂ from max_eq_right h, hy₂, hz₂.1]
        · rw [show K = k₁ from max_eq_left h, hy₁, hz₁.1]
      · split_ifs with h
        · exact hm₁ u h
        · exact mem_univ _
      · split_ifs with h
        · exact hm₂ u h
        · exact mem_univ _
    · rintro ⟨hy, hm⟩
      refine ⟨⟨?_, fun u hu => ?_⟩, ?_, fun u hu => ?_⟩
      · rw [truncate_eq_of_le hy (le_max_left _ _), hz₁.1]
      · have := (hm u (Finset.mem_union_left _ hu)).1
        rwa [ite_eq_left hu] at this
      · rw [truncate_eq_of_le hy (le_max_right _ _), hz₂.1]
      · have := (hm u (Finset.mem_union_right _ hu)).2
        rwa [ite_eq_left hu] at this

private theorem frontier_ball_null (a r : ℝ) (hr : 0 < r) :
    unitMarkLaw.toMeasure (frontier (Metric.ball a r)) = 0 := by
  rw [Real.ball_eq_Ioo, frontier_Ioo (by linarith), Set.insert_eq]
  exact measure_union_null (unitMarkLaw_measure_singleton _) (unitMarkLaw_measure_singleton _)

/-- Raw cylinders contain arbitrarily small neighbourhoods of every raw marked tree. -/
private theorem exists_rawCylinders_mem_nhds (G : Set (EdgeMarkedTree ℝ)) (hG : IsOpen G)
    (x : EdgeMarkedTree ℝ) (hx : x ∈ G) : ∃ s ∈ rawCylinders, s ∈ 𝓝 x ∧ s ⊆ G := by
  rcases x with ⟨T₀, ℓ₀⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds hx)
  obtain ⟨U, hU, hUA⟩ := (mem_nhds_induced Subtype.val T₀ A).mp hA
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hIt⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hB
  obtain ⟨I', t', ht', hIt'⟩ := hB
  choose r hr hball using fun u => Metric.mem_nhds_iff.mp (ht' u)
  let k := (I ∪ I').sup List.length + 1
  have hlen : ∀ u ∈ I ∪ I', u.length < k := fun u hu => Nat.lt_succ_of_le (Finset.le_sup hu)
  have hcond : ∀ u ∈ I', u.length ≤ k ∧ IsOpen (Metric.ball (ℓ₀ u) (r u)) ∧
      unitMarkLaw.toMeasure (frontier (Metric.ball (ℓ₀ u) (r u))) = 0 := fun u hu =>
    ⟨(hlen u (Finset.mem_union_right _ hu)).le, Metric.isOpen_ball,
      frontier_ball_null _ _ (hr u)⟩
  refine ⟨rawCyl k (truncate k T₀) I' fun u => Metric.ball (ℓ₀ u) (r u),
    ⟨k, _, I', _, hcond, rfl⟩, ?_, ?_⟩
  · exact (isOpen_rawCyl fun u hu => (hcond u hu).2.1).mem_nhds
      ⟨rfl, fun u _ => Metric.mem_ball_self (hr u)⟩
  · rintro ⟨T, ℓ⟩ ⟨htr, hm⟩
    apply hAB
    refine ⟨hUA (hIt fun u hu => ?_), hIt' fun u hu => hball u (hm u hu)⟩
    change T.val u ∈ t u
    rw [val_eq_of_truncate_eq htr (hlen u (Finset.mem_union_left _ hu))]
    exact mem_of_mem_nhds (ht u)

/-! ### Raw laws -/

/-- The fixed-tree raw rank kernel, before cleaning. -/
private def rawRankKernel (T : Tree) : Measure (EdgeMarkedTree ℝ) :=
  open scoped Classical in
  if hT : FiniteVertices T then
    Measure.map (fun ℓ : PlaneEdgeMarks ℝ => ((T, fun u => ℓ (u.map Nat.pred)) :
      EdgeMarkedTree ℝ))
      (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
  else 0

private theorem measurable_rawRankMap (T : Tree) :
    Measurable (fun ℓ : PlaneEdgeMarks ℝ => ((T, fun u => ℓ (u.map Nat.pred)) :
      EdgeMarkedTree ℝ)) := by
  apply Measurable.prodMk measurable_const
  exact measurable_pi_iff.mpr fun u => measurable_pi_iff.mp measurable_id (u.map Nat.pred)

/-- The finite-vertex subtype of locally finite trees is countable. -/
theorem countable_finiteVertices : {T : Tree | FiniteVertices T}.Countable := by
  let _ : Countable {T : Tree // FiniteVertices T} :=
    Countable.of_equiv PlaneTree PlaneTree.equivFiniteVertices
  rw [show {T : Tree | FiniteVertices T} =
    Set.range (fun T : {T : Tree // FiniteVertices T} => T.1) by
      ext T
      exact ⟨fun hT => ⟨⟨T, hT⟩, rfl⟩, by rintro ⟨T, rfl⟩; exact T.2⟩]
  exact Set.countable_range _

private theorem measurable_rawRankKernel : Measurable rawRankKernel := by
  apply measurable_of_measurable_on_compl_countable _ countable_finiteVertices
  have hz : ({T : Tree | FiniteVertices T}ᶜ.domRestrict rawRankKernel) = fun _ => 0 := by
    funext T
    have hT : ¬FiniteVertices T.1 := T.property
    simp [rawRankKernel, hT]
  rw [hz]
  exact measurable_const

private theorem rawRankKernel_le_one (T : Tree) (s : Set (EdgeMarkedTree ℝ)) :
    rawRankKernel T s ≤ 1 := by
  classical
  by_cases hT : FiniteVertices T
  · rw [rawRankKernel, dite_eq_left hT]
    exact prob_le_one
  · simp [rawRankKernel, hT]

/-- The raw size-conditioned source evaluated on a genuine-edge cylinder. -/
private theorem rawSource_apply_toReal (n k : ℕ) (t : PlaneTree)
    {A : Set (Fin (t.size - 1) → ℝ)} (hA : MeasurableSet A) :
    (Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]) rawRankKernel
      {x : EdgeMarkedTree ℝ | truncate k x.1 = t ∧ edgeMarkVector t x.2 ∈ A}).toReal =
      ∫ T, Set.indicator {T : Tree | truncate k T = t}
        (fun T =>
          open scoped Classical in
          if hT : FiniteVertices T ∧ truncate k T = t then
            let S : PlaneTree := PlaneTree.equivFiniteVertices.symm ⟨T, hT.1⟩
            ((uniformEdgeOrderLaw S).toMeasure {ℓ | planeEdgeMarkVector t ℓ ∈ A}).toReal
          else 0) T ∂(bienaymeLaw (poissonMeasure 1))[|sizeEvent n] := by
  classical
  let D := {x : EdgeMarkedTree ℝ | truncate k x.1 = t ∧ edgeMarkVector t x.2 ∈ A}
  have hD : MeasurableSet D :=
    ((LocallyFinite.measurableSet_truncate_eq k t).preimage measurable_fst).inter
      (hA.preimage ((continuous_edgeMarkVector t).comp continuous_snd).measurable)
  have hmass : Measurable (fun T => rawRankKernel T D) :=
    (Measure.measurable_measure.mp measurable_rawRankKernel) _ hD
  have hlt : ∀ T, rawRankKernel T D < ∞ := fun T =>
    (rawRankKernel_le_one T D).trans_lt ENNReal.one_lt_top
  change (Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent n]) rawRankKernel D).toReal
    = _
  rw [Measure.bind_apply hD measurable_rawRankKernel.aemeasurable,
    ← integral_toReal hmass.aemeasurable (Filter.Eventually.of_forall hlt)]
  congr 1
  funext T
  by_cases hfin : FiniteVertices T
  · rw [rawRankKernel, dite_eq_left hfin, Measure.map_apply (measurable_rawRankMap T) hD]
    by_cases htr : truncate k T = t
    · rw [Set.indicator_of_mem (s := {T : Tree | truncate k T = t}) htr,
        dite_eq_left ⟨hfin, htr⟩]
      congr 2
      ext ℓ
      simp only [D, mem_preimage, mem_ofPred_eq, htr, true_and]
      have hvec : edgeMarkVector t (fun u => ℓ (u.map Nat.pred)) = planeEdgeMarkVector t ℓ := by
        funext i
        simp [edgeMarkVector, planeEdgeMarkVector, PlaneTree.positiveAddress, List.map_map,
          Function.comp_def]
      rw [hvec]
    · rw [Set.indicator_of_notMem (s := {T : Tree | truncate k T = t}) htr]
      have hempty : (fun ℓ : PlaneEdgeMarks ℝ => ((T, fun u => ℓ (u.map Nat.pred)) :
          EdgeMarkedTree ℝ)) ⁻¹' D = ∅ := by
        ext ℓ
        simp [D, htr]
      rw [hempty]
      simp
  · have hk : rawRankKernel T = 0 := by simp [rawRankKernel, hfin]
    rw [hk]
    by_cases htr : truncate k T = t
    · rw [Set.indicator_of_mem (s := {T : Tree | truncate k T = t}) htr,
        dite_eq_right (fun h => hfin h.1)]
      simp
    · rw [Set.indicator_of_notMem (s := {T : Tree | truncate k T = t}) htr]
      simp

/-- The raw independent-mark target evaluated on a genuine-edge cylinder. -/
private theorem rawTarget_apply (P : Measure Tree) (k : ℕ)
    (t : PlaneTree) {A : Set (Fin (t.size - 1) → ℝ)} (hA : MeasurableSet A) :
    (P.prod unitIidEdgeMarkLaw.toMeasure)
      {x : EdgeMarkedTree unitInterval |
        truncate k x.1 = t ∧ edgeMarkVector t (fun u => (x.2 u : ℝ)) ∈ A} =
      P {T | truncate k T = t} * (unitIidMarginalLaw (t.size - 1)).toMeasure A := by
  let e : Fin (t.size - 1) → Address := fun i =>
    PlaneTree.positiveAddress (nonRootDfsAddress t i)
  have he : Function.Injective e :=
    positiveAddress_injective.comp (nonRootDfsAddress_injective t)
  have hsel : Measurable (fun ℓ : EdgeMarks unitInterval => fun i => ℓ (e i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hcoe : Measurable (fun z : Fin (t.size - 1) → unitInterval => fun i => (z i : ℝ)) :=
    measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have hset : {x : EdgeMarkedTree unitInterval |
      truncate k x.1 = t ∧ edgeMarkVector t (fun u => (x.2 u : ℝ)) ∈ A} =
      {T : Tree | truncate k T = t} ×ˢ
        ((fun ℓ : EdgeMarks unitInterval => fun i => ℓ (e i)) ⁻¹'
          ((fun z : Fin (t.size - 1) → unitInterval => fun i => (z i : ℝ)) ⁻¹' A)) := by
    ext x
    rfl
  rw [hset, Measure.prod_prod]
  congr 1
  have h := congrArg (fun Q : ProbabilityMeasure (Fin (t.size - 1) → ℝ) => Q.toMeasure A)
    (iidEdgeMarkVectorLaw_map_coe he)
  simp only [ProbabilityMeasure.toMeasure_map, iidEdgeMarkVectorLaw] at h
  rw [Measure.map_apply hcoe hA, Measure.map_apply hsel (hcoe hA)] at h
  exact h

/-- Convergence of the cleaned raw laws on every raw cylinder. -/
private theorem tendsto_rawCyl (s : Set (EdgeMarkedTree ℝ)) (hs : s ∈ rawCylinders) :
    Tendsto (fun n => ((Measure.map cleanMarks (Measure.bind
        ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)]) rawRankKernel)) s).toReal) atTop
      (𝓝 ((Measure.map (fun x : EdgeMarkedTree unitInterval =>
        cleanMarks (x.1, fun u => (x.2 u : ℝ)))
          ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
            (by simp [offspringMean_poisson_one])).prod
              unitIidEdgeMarkLaw.toMeasure)) s).toReal) := by
  obtain ⟨k, t, F, I, hcond, rfl⟩ := hs
  have hF : ∀ u ∈ F, u.length ≤ k := fun u hu => (hcond u hu).1
  have hI : ∀ u ∈ F, IsOpen (I u) := fun u hu => (hcond u hu).2.1
  let A := rawCylVec t F I
  have hA : MeasurableSet A := (isOpen_rawCylVec hI).measurableSet
  have hmeas : MeasurableSet (rawCyl k t F I) := (isOpen_rawCyl hI).measurableSet
  have hpre : cleanMarks ⁻¹' rawCyl k t F I =
      {x : EdgeMarkedTree ℝ | truncate k x.1 = t ∧ edgeMarkVector t x.2 ∈ A} := by
    ext x
    exact cleanMarks_mem_rawCyl_iff hF x
  have hcoe : Measurable (fun x : EdgeMarkedTree unitInterval =>
      ((x.1, fun u => (x.2 u : ℝ)) : EdgeMarkedTree ℝ)) := by
    apply Measurable.prodMk measurable_fst
    exact measurable_pi_iff.mpr fun u =>
      measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_id u).comp measurable_snd)
  have hpre' : (fun x : EdgeMarkedTree unitInterval => cleanMarks (x.1, fun u => (x.2 u : ℝ))) ⁻¹'
      rawCyl k t F I = {x : EdgeMarkedTree unitInterval |
        truncate k x.1 = t ∧ edgeMarkVector t (fun u => (x.2 u : ℝ)) ∈ A} := by
    ext x
    exact cleanMarks_mem_rawCyl_iff hF (x.1, fun u => (x.2 u : ℝ))
  have hfrontier : (unitIidMarginalLaw (t.size - 1)).toMeasure (frontier A) = 0 := by
    apply measure_mono_null (frontier_rawCylVec_subset hI)
    refine (measure_biUnion_null_iff F.countable_toSet).mpr fun u hu => ?_
    refine measure_iUnion_null fun i => ?_
    exact Measure.pi_eval_preimage_null (fun _ => unitMarkLaw.toMeasure) (hcond u hu).2.2
  have hlim := (tendsto_cond_sizeEvent_uniformEdgeOrder_set_poisson_one k t A hA
    hfrontier).comp (tendsto_add_atTop_nat 1)
  have hmc : Measurable (fun x : EdgeMarkedTree unitInterval =>
      cleanMarks (x.1, fun u => (x.2 u : ℝ))) := measurable_cleanMarks.comp hcoe
  rw [Measure.map_apply hmc hmeas, hpre', rawTarget_apply _ k t hA, ENNReal.toReal_mul]
  refine hlim.congr fun n => ?_
  rw [Function.comp_apply, Measure.map_apply measurable_cleanMarks hmeas, hpre,
    rawSource_apply_toReal (n + 1) k t hA]

private noncomputable def cleanedPoissonSource (n : ℕ) : Measure (EdgeMarkedTree ℝ) :=
  Measure.map cleanMarks (Measure.bind
    ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)]) rawRankKernel)

private noncomputable def cleanedPoissonTarget : Measure (EdgeMarkedTree ℝ) :=
  Measure.map (cleanMarks ∘ fun x : EdgeMarkedTree unitInterval =>
    ((x.1, fun u => (x.2 u : ℝ)) : EdgeMarkedTree ℝ))
    ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
      (by simp [offspringMean_poisson_one])).prod unitIidEdgeMarkLaw.toMeasure)

private theorem isProbabilityMeasure_cleanedPoissonTarget :
    IsProbabilityMeasure cleanedPoissonTarget := by
  rw [cleanedPoissonTarget]
  infer_instance

private theorem map_cleanedPoissonSource
    (μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0)) (n : ℕ) :
    Measure.map pointedShape (cleanedPoissonSource n) = (μ n).toMeasure := by
  have hshape : pointedShape ∘ cleanMarks = pointedShape := funext pointedShape_cleanMarks
  rw [hμ n, cleanedPoissonSource,
    Measure.map_map measurable_pointedShape measurable_cleanMarks, hshape,
    Measure.map_bind measurable_rawRankKernel.aemeasurable measurable_pointedShape.aemeasurable]
  congr 1
  funext T
  by_cases hT : FiniteVertices T
  · rw [rawRankKernel, dite_eq_left hT, dite_eq_left hT,
      Measure.map_map measurable_pointedShape (measurable_rawRankMap T)]
    rfl
  · rw [rawRankKernel, dite_eq_right hT, dite_eq_right hT, Measure.map_zero]

private theorem map_cleanedPoissonTarget (ν : ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hν : ν.toMeasure = Measure.map
      (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ)))
      ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])).prod unitIidEdgeMarkLaw.toMeasure)) :
    Measure.map pointedShape cleanedPoissonTarget = ν.toMeasure := by
  have hcoe : Measurable (fun x : EdgeMarkedTree unitInterval =>
    ((x.1, fun u => (x.2 u : ℝ)) : EdgeMarkedTree ℝ)) := by
    apply Measurable.prodMk measurable_fst
    exact measurable_pi_iff.mpr fun u =>
      measurable_subtype_coe.comp ((measurable_pi_iff.mp measurable_id u).comp measurable_snd)
  have hshape : pointedShape ∘ cleanMarks = pointedShape := funext pointedShape_cleanMarks
  rw [hν, cleanedPoissonTarget,
    Measure.map_map measurable_pointedShape (measurable_cleanMarks.comp hcoe),
    ← Function.comp_assoc, hshape]
  rfl

private theorem isProbabilityMeasure_cleanedPoissonSource
    (μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0)) (n : ℕ) : IsProbabilityMeasure (cleanedPoissonSource n) := by
  have : IsProbabilityMeasure (Measure.map pointedShape (cleanedPoissonSource n)) := by
    rw [map_cleanedPoissonSource μ hμ n]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map measurable_pointedShape.aemeasurable

private theorem tendsto_cleanedPoissonSource
    (μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0)) :
    let src : ℕ → ProbabilityMeasure (EdgeMarkedTree ℝ) := fun n => ⟨cleanedPoissonSource n,
      isProbabilityMeasure_cleanedPoissonSource μ hμ n⟩
    Tendsto src atTop (𝓝 (⟨cleanedPoissonTarget, isProbabilityMeasure_cleanedPoissonTarget⟩ :
      ProbabilityMeasure (EdgeMarkedTree ℝ))) := by
  classical
  let src : ℕ → ProbabilityMeasure (EdgeMarkedTree ℝ) := fun n => ⟨cleanedPoissonSource n,
    isProbabilityMeasure_cleanedPoissonSource μ hμ n⟩
  let tgt : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
    ⟨cleanedPoissonTarget, isProbabilityMeasure_cleanedPoissonTarget⟩
  have hraw : Tendsto src atTop (𝓝 tgt) := by
    refine isPiSystem_rawCylinders.tendsto_probabilityMeasure_of_tendsto_of_mem
      (fun s hs => ?_) exists_rawCylinders_mem_nhds (fun s hs => ?_)
    · obtain ⟨k, t, F, I, hcond, rfl⟩ := hs
      exact (isOpen_rawCyl fun u hu => (hcond u hu).2.1).measurableSet
    · apply NNReal.tendsto_coe.mp
      simp only [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real]
      exact tendsto_rawCyl s hs
  exact hraw

/-- The raw whole-space weak limit gives open-set liminf inequalities after the continuous
pointed-shape pushforward, without requiring extra topology on the pointed quotient. -/
theorem le_liminf_open_pointed_uniformEdgeOrder_poisson_one_of_eq
    (μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (ν : ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0))
    (hν : ν.toMeasure = Measure.map
      (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ)))
      ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])).prod unitIidEdgeMarkLaw.toMeasure))
    (G : Set (PointedEdgeMarkedTree ℝ)) (hG : IsOpen G) :
    ν.toMeasure G ≤ atTop.liminf fun n => (μ n).toMeasure G := by
  let src : ℕ → ProbabilityMeasure (EdgeMarkedTree ℝ) := fun n => ⟨cleanedPoissonSource n,
    isProbabilityMeasure_cleanedPoissonSource μ hμ n⟩
  let tgt : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
    ⟨cleanedPoissonTarget, isProbabilityMeasure_cleanedPoissonTarget⟩
  have hraw := tendsto_cleanedPoissonSource μ hμ
  have ho := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hraw
    (hG.preimage continuous_pointedShape)
  have ht : cleanedPoissonTarget (pointedShape ⁻¹' G) = ν.toMeasure G := by
    rw [← Measure.map_apply measurable_pointedShape hG.measurableSet,
      map_cleanedPoissonTarget ν hν]
  have hs (n : ℕ) : cleanedPoissonSource n (pointedShape ⁻¹' G) = (μ n).toMeasure G := by
    rw [← Measure.map_apply measurable_pointedShape hG.measurableSet,
      map_cleanedPoissonSource μ hμ n]
  change cleanedPoissonTarget (pointedShape ⁻¹' G) ≤ atTop.liminf
    (fun n => cleanedPoissonSource n (pointedShape ⁻¹' G)) at ho
  rw [ht] at ho
  simp_rw [hs] at ho
  exact ho

/-- **Whole-space weak limit, raw form.** If two families of laws on pointed shapes are the
size-conditioned uniformly edge-ordered Poisson(1) source and the iid-marked Poisson(1) Kesten
target, then the source converges weakly to the target. -/
theorem tendsto_pointed_uniformEdgeOrder_poisson_one_of_eq
    (μ : ℕ → ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (ν : ProbabilityMeasure (PointedEdgeMarkedTree ℝ))
    (hμ : ∀ n, (μ n).toMeasure =
      Measure.bind ((bienaymeLaw (poissonMeasure 1))[|sizeEvent (n + 1)])
        (fun T => open scoped Classical in
          if hT : FiniteVertices T then
            Measure.map
              (fun ℓ : PlaneEdgeMarks ℝ => pointedShape (T, fun u => ℓ (u.map Nat.pred)))
              (uniformEdgeOrderLaw (PlaneTree.equivFiniteVertices.symm ⟨T, hT⟩)).toMeasure
          else 0))
    (hν : ν.toMeasure = Measure.map
      (fun x : EdgeMarkedTree unitInterval => pointedShape (x.1, fun u => (x.2 u : ℝ)))
      ((treeLaw (poissonMeasure 1) (by simp [offspringMean_poisson_one])
        (by simp [offspringMean_poisson_one])).prod unitIidEdgeMarkLaw.toMeasure)) :
    Tendsto μ atTop (𝓝 ν) := by
  let src : ℕ → ProbabilityMeasure (EdgeMarkedTree ℝ) := fun n => ⟨cleanedPoissonSource n,
    isProbabilityMeasure_cleanedPoissonSource μ hμ n⟩
  let tgt : ProbabilityMeasure (EdgeMarkedTree ℝ) :=
    ⟨cleanedPoissonTarget, isProbabilityMeasure_cleanedPoissonTarget⟩
  have hraw := tendsto_cleanedPoissonSource μ hμ
  have hmap := (ProbabilityMeasure.continuous_map continuous_pointedShape).continuousAt.tendsto.comp
    hraw
  have hμeq : μ = fun n => (src n).map pointedShape :=
    funext fun n => Subtype.ext (map_cleanedPoissonSource μ hμ n).symm
  have hνeq : ν = tgt.map pointedShape := Subtype.ext (map_cleanedPoissonTarget ν hν).symm
  rw [hμeq, hνeq]
  exact hmap

end BGW.Spine

end
