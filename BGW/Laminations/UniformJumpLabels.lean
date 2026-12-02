/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.DecoratedFaces
public import BGW.Laminations.CodedRangeMeasurable
public import BGW.Laminations.CadlagApproximation
public import BGW.Skorokhod.JumpEnumeration
public import BGW.Skorokhod.JumpMatching
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
import all BGW.Laminations.CodedRangeMeasurableAux
import all BGW.Laminations.CodedRangeMeasurableAuxJoint
import all BGW.Laminations.DecoratedFacesAux
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Uniform labels on the jumps of a càdlàg path

Source: [KortchemskiMarzouk2015], §3.3: the definition of the uniform stable triangulation and
its minimum-avoidance argument.

For a càdlàg path, sequence-space uniform labels are transported to its jump times through the
first covering index. The resulting label law has independent uniform coordinates at positive
jumps and deterministic zero coordinates elsewhere. Under excursion hypotheses, almost surely no
special vertex of a positive jump is a local-minimum time. The coded range of the uniformly labelled
jump chords is measurable in the path and label data, giving almost-everywhere measurability of the
triangulated compact on the regular excursion domain.
-/

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

open DecoratedFaces

/-- For a fixed path and jump time, the special vertex depends measurably on its label. At a
nonnegative jump, monotonicity gives measurability; at a strictly negative jump, the map is
constant `u`. -/
theorem measurable_jumpLabelPoint (Z : D 1 ℝ) (u : unitInterval) :
    Measurable (jumpLabelPoint Z u) := by
  by_cases h : Function.leftLim Z u ≤ Z u
  · exact (monotone_jumpLabelPoint Z h).measurable
  · have hneg : Z u - Function.leftLim Z u < 0 := sub_neg.mpr (lt_of_not_ge h)
    have heq : jumpLabelPoint Z u = fun _ => u := by
      funext x
      apply le_antisymm
      · apply sInf_le
        have hmul : (Z u - Function.leftLim Z u) * (x : ℝ) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le x.2.1
        exact ⟨le_rfl, by nlinarith⟩
      · exact le_jumpLabelPoint Z u x
    rw [heq]
    exact measurable_const

/-- Rational special vertices are dense in the face boundary. The closure is essential: the
one-fifth fixture has the omitted boundary point `22/25`. -/
theorem faceBoundary_subset_closure_range_jumpLabelPoint_rat (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) {u : unitInterval} (hu : 0 < pathJump Z u) :
    faceBoundary Z u ⊆ closure (range fun q : ℚ =>
      jumpLabelPoint Z u (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
  exact CodedRangeMeasurable.faceBoundary_subset_closure_range_jumpLabelPoint_rat_aux
    Z hZ1 hZpos hjump hmin hafter hbefore hu

/-- Indices for a rational diagonal, both orders of every enumerated jump/return chord, and both
orders of every rational special-vertex fan chord. -/
abbrev UniformJumpChordIndex := ℚ ⊕ (ℕ × Bool) ⊕ (ℕ × ℚ × Bool)

/-- The explicit countable chord family coding a decorated lamination. At index `n`, off-jump cover
values are allowed: the resulting fan pairs are harmless diagonal chords. Boolean indices select
reversal when true. -/
noncomputable def uniformJumpChordFamily (Z : D 1 ℝ) (ℓ : unitInterval → unitInterval)
    (i : UniformJumpChordIndex) : unitInterval × unitInterval :=
  let turn : Bool → (unitInterval × unitInterval) → unitInterval × unitInterval :=
    fun b p => if b then Prod.swap p else p
  match i with
  | .inl q =>
      (Set.projIcc 0 1 zero_le_one (q : ℝ), Set.projIcc 0 1 zero_le_one (q : ℝ))
  | .inr (.inl (n, b)) =>
      let u := unitJumpTimeCover n Z
      turn b (jumpLabelPoint Z u 0, jumpLabelPoint Z u 1)
  | .inr (.inr (n, q, b)) =>
      let u := unitJumpTimeCover n Z
      turn b (jumpLabelPoint Z u (ℓ u),
        jumpLabelPoint Z u (Set.projIcc 0 1 zero_le_one (q : ℝ)))

private theorem jumpLabelPoint_eq_of_nonpos (Z : D 1 ℝ) {u : unitInterval}
    (hu : Z u - Function.leftLim Z u ≤ 0) (x : unitInterval) : jumpLabelPoint Z u x = u := by
  apply le_antisymm
  · apply sInf_le
    refine ⟨le_rfl, ?_⟩
    have hmul : (Z u - Function.leftLim Z u) * (x : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hu x.2.1
    nlinarith
  · exact le_jumpLabelPoint Z u x

private theorem jumpLabelPoint_one_eq_of_nonpos (Z : D 1 ℝ) {u : unitInterval}
    (hu : Z u - Function.leftLim Z u ≤ 0) : jumpLabelPoint Z u 1 = u :=
  jumpLabelPoint_eq_of_nonpos Z hu 1

private theorem uniformJumpChordFamily_subset (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (ℓ : unitInterval → unitInterval) :
    range (uniformJumpChordFamily Z ℓ) ⊆ triangulatedChordRelation Z ℓ := by
  rintro p ⟨i, rfl⟩
  rcases i with q | ⟨n, b⟩ | ⟨n, q, b⟩
  · exact Or.inl (Or.inl rfl)
  · let u := unitJumpTimeCover n Z
    by_cases hu : 0 < pathJump Z u
    · have hfr := isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hu
      cases b
      · exact Or.inl (Or.inr (Or.inl (by simpa [uniformJumpChordFamily, u] using hfr)))
      · exact Or.inl (Or.inr (Or.inr (by simpa [uniformJumpChordFamily, u] using hfr)))
    · have hone := jumpLabelPoint_one_eq_of_nonpos Z (not_lt.mp hu)
      cases b <;> simp [uniformJumpChordFamily, u, hone] <;> exact Or.inl (Or.inl rfl)
  · let u := unitJumpTimeCover n Z
    by_cases hu : 0 < pathJump Z u
    · have hmem := jumpLabelPoint_mem_faceBoundary Z hZ1 hZpos hjump u
        (Set.projIcc 0 1 zero_le_one (q : ℝ))
      cases b
      · exact Or.inr ⟨u, hu, _, hmem, Or.inl (by simp [uniformJumpChordFamily, u])⟩
      · exact Or.inr ⟨u, hu, _, hmem, Or.inr (by simp [uniformJumpChordFamily, u])⟩
    · have heq := jumpLabelPoint_eq_of_nonpos Z (not_lt.mp hu)
      cases b <;> simp [uniformJumpChordFamily, u, heq] <;> exact Or.inl (Or.inl rfl)

private theorem diagonal_mem_closure_uniformJumpChordFamily (Z : D 1 ℝ)
    (ℓ : unitInterval → unitInterval) (s : unitInterval) :
    (s, s) ∈ closure (range (uniformJumpChordFamily Z ℓ)) := by
  obtain ⟨q, -, -, hq⟩ := Real.exists_seq_rat_strictMono_tendsto (s : ℝ)
  let c : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hcs : c (s : ℝ) = s := by
    exact Set.projIcc_of_mem zero_le_one s.2
  have hlim : Tendsto (fun n => c (q n : ℝ)) atTop (𝓝 s) := by
    rw [← hcs]
    exact continuous_projIcc.continuousAt.tendsto.comp hq
  apply isClosed_closure.mem_of_tendsto (hlim.prodMk_nhds hlim)
  exact Eventually.of_forall fun n => subset_closure ⟨Sum.inl (q n), rfl⟩

private theorem jumpCadlag_subset_closure_uniformJumpChordFamily (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (ℓ : unitInterval → unitInterval) :
    jumpCadlagChordRelation Z ⊆ closure (range (uniformJumpChordFamily Z ℓ)) := by
  rintro p (hp | hp | hp)
  · rw [show p = (p.1, p.1) from Prod.ext rfl hp.symm]
    exact diagonal_mem_closure_uniformJumpChordFamily Z ℓ p.1
  · obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z p.1 (sub_ne_zero.mp (ne_of_gt hp.1))
    have hfr : IsFirstReturn Z (unitJumpTimeCover n Z)
        (jumpLabelPoint Z (unitJumpTimeCover n Z) 1) := by
      rw [hn]
      exact isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hp.1
    have hfr' : IsFirstReturn Z p.1 (jumpLabelPoint Z p.1 1) := hn ▸ hfr
    have heq := isFirstReturn_right_unique Z hp.2 hfr'
    apply subset_closure
    refine ⟨Sum.inr (Sum.inl (n, false)), ?_⟩
    simp [uniformJumpChordFamily, hn]
    exact Prod.ext rfl heq.symm
  · obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z p.2 (sub_ne_zero.mp (ne_of_gt hp.1))
    have hfr : IsFirstReturn Z (unitJumpTimeCover n Z)
        (jumpLabelPoint Z (unitJumpTimeCover n Z) 1) := by
      rw [hn]
      exact isFirstReturn_jumpLabelPoint_one Z hZ1 hZpos hp.1
    have hfr' : IsFirstReturn Z p.2 (jumpLabelPoint Z p.2 1) := hn ▸ hfr
    have heq := isFirstReturn_right_unique Z hp.2 hfr'
    apply subset_closure
    refine ⟨Sum.inr (Sum.inl (n, true)), ?_⟩
    simp [uniformJumpChordFamily, hn]
    exact Prod.ext heq.symm rfl

private theorem fan_turn_mem_closure_uniformJumpChordFamily (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (ℓ : unitInterval → unitInterval)
    {u : unitInterval} (hu : 0 < pathJump Z u) (r : unitInterval)
    (hr : r ∈ faceBoundary Z u) (b : Bool) :
    (if b then (r, jumpLabelPoint Z u (ℓ u)) else (jumpLabelPoint Z u (ℓ u), r)) ∈
      closure (range (uniformJumpChordFamily Z ℓ)) := by
  obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 Z u (sub_ne_zero.mp (ne_of_gt hu))
  have hr' : r ∈ closure (range fun q : ℚ => jumpLabelPoint Z (unitJumpTimeCover n Z)
      (Set.projIcc 0 1 zero_le_one (q : ℝ))) := by
    rw [hn]
    exact faceBoundary_subset_closure_range_jumpLabelPoint_rat
      Z hZ1 hZpos hjump hmin hafter hbefore hu hr
  obtain ⟨ts, hts, htlim⟩ := mem_closure_iff_seq_limit.mp hr'
  choose q hq using hts
  have htend : Tendsto (fun k => if b then (ts k, jumpLabelPoint Z u (ℓ u))
      else (jumpLabelPoint Z u (ℓ u), ts k)) atTop
      (𝓝 (if b then (r, jumpLabelPoint Z u (ℓ u)) else (jumpLabelPoint Z u (ℓ u), r))) := by
    cases b
    · simpa using tendsto_const_nhds.prodMk_nhds htlim
    · simpa using htlim.prodMk_nhds tendsto_const_nhds
  apply isClosed_closure.mem_of_tendsto htend
  apply Eventually.of_forall
  intro k
  apply subset_closure
  refine ⟨Sum.inr (Sum.inr (n, q k, b)), ?_⟩
  have hqk : jumpLabelPoint Z u (Set.projIcc 0 1 zero_le_one (q k : ℝ)) = ts k := by
    rw [← hn]
    exact hq k
  cases b <;> simp [uniformJumpChordFamily, hn, hqk]

private theorem triangulated_subset_closure_uniformJumpChordFamily (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    (ℓ : unitInterval → unitInterval) :
    triangulatedChordRelation Z ℓ ⊆ closure (range (uniformJumpChordFamily Z ℓ)) := by
  rintro p (hp | ⟨u, hu, r, hr, hp | hp⟩)
  · have hp' : p ∈ closure (jumpCadlagChordRelation Z) := by
      rwa [closure_jumpCadlagChordRelation Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore
        hlocal]
    exact (closure_minimal (jumpCadlag_subset_closure_uniformJumpChordFamily Z hZ1 hZpos ℓ)
      isClosed_closure) hp'
  · rw [hp]
    exact fan_turn_mem_closure_uniformJumpChordFamily Z hZ1 hZpos hjump hmin hafter hbefore
      ℓ hu r hr false
  · rw [hp]
    exact fan_turn_mem_closure_uniformJumpChordFamily Z hZ1 hZpos hjump hmin hafter hbefore
      ℓ hu r hr true

/-- Under the excursion and regularity hypotheses, decorated compact coding is coding by the
explicit countable family. The diagonal and return chords account for `cadlagChordRelation`; fan
closure accounts for every face-boundary point. -/
theorem triangulatedCompacts_eq_codedRange_uniformJumpChordFamily (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z)
    (ℓ : unitInterval → unitInterval) :
    triangulatedCompacts Z ℓ =
      codedCompactsOfRelation (range (uniformJumpChordFamily Z ℓ)) := by
  have hclosure : closure (range (uniformJumpChordFamily Z ℓ)) =
      triangulatedChordRelation Z ℓ := by
    apply le_antisymm
    · exact closure_minimal (uniformJumpChordFamily_subset Z hZ1 hZpos hjump ℓ)
        (isClosed_triangulatedChordRelation Z hZ0 hZ1 hZpos hjump hmin hafter hbefore hlocal ℓ)
    · exact triangulated_subset_closure_uniformJumpChordFamily
        Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal ℓ
  unfold triangulatedCompacts
  rw [← hclosure]
  exact CodedRangeMeasurable.codedCompactsOfRelation_closure_aux _

/-- Each member of the explicit countable family is measurable in arbitrary time-indexed labels
at a fixed path. -/
theorem measurable_uniformJumpChordFamily (Z : D 1 ℝ) (i : UniformJumpChordIndex) :
    Measurable (fun ℓ : unitInterval → unitInterval => uniformJumpChordFamily Z ℓ i) := by
  rcases i with q | ⟨n, b⟩ | ⟨n, q, b⟩
  · exact measurable_const
  · exact measurable_const
  · let u := unitJumpTimeCover n Z
    have hpoint := measurable_jumpLabelPoint Z u
    have h₁ : Measurable (fun ℓ : unitInterval → unitInterval =>
        jumpLabelPoint Z u (ℓ u)) := hpoint.comp (measurable_pi_apply u)
    have h₂ : Measurable (fun _ : unitInterval → unitInterval =>
        jumpLabelPoint Z u (Set.projIcc 0 1 zero_le_one (q : ℝ))) := measurable_const
    cases b
    · exact h₁.prodMk h₂
    · exact h₂.prodMk h₁

/-- At a fixed regular path, decorated compact coding is measurable in arbitrary time-indexed
labels. -/
theorem measurable_triangulatedCompacts (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z) :
    @Measurable _ _ _ (borel _) (triangulatedCompacts Z) := by
  rw [show triangulatedCompacts Z = (fun ℓ =>
      codedCompactsOfRelation (range (uniformJumpChordFamily Z ℓ))) by
    funext ℓ
    exact triangulatedCompacts_eq_codedRange_uniformJumpChordFamily
      Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore hlocal ℓ]
  exact measurable_codedRange (fun i => measurable_uniformJumpChordFamily Z i)

open scoped Classical in
/-- Transport sequence labels by using the first covering index at a covered positive jump. Return
zero at every nonpositive jump and at an uncovered positive jump. -/
def seqJumpLabellingOf (e : ℕ → D 1 ℝ → unitInterval) (Z : D 1 ℝ)
    (ω : ℕ → unitInterval) : unitInterval → unitInterval := fun u =>
  if h : 0 < pathJump Z u ∧ ∃ n, e n Z = u then ω (Nat.find h.2) else 0

/-- The time-indexed labelling transported from the jump cover. -/
def seqJumpLabelling : D 1 ℝ → (ℕ → unitInterval) → unitInterval → unitInterval :=
  seqJumpLabellingOf unitJumpTimeCover

/-- Joint measurability of evaluation after transporting sequence-space labels through a measurable
cover and a measurable evaluation time. -/
theorem measurable_seqJumpLabelling_apply {e : ℕ → D 1 ℝ → unitInterval}
    (he : ∀ n, Measurable (e n)) {s : D 1 ℝ → unitInterval} (hs : Measurable s) :
    Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) =>
      seqJumpLabellingOf e p.1 p.2 (s p.1)) := by
  classical
  let A : Set (D 1 ℝ × (ℕ → unitInterval)) :=
    {p | 0 < pathJump p.1 (s p.1) ∧ ∃ n, e n p.1 = s p.1}
  have heval : Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) => p.1 (s p.1)) :=
    measurable_eval₂.comp (measurable_fst.prodMk (hs.comp measurable_fst))
  have hleft : Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) =>
      Function.leftLim p.1 (s p.1)) :=
    measurable_unitLeftLim.comp (measurable_fst.prodMk (hs.comp measurable_fst))
  have hA : MeasurableSet A := by
    apply MeasurableSet.inter
    · exact measurableSet_lt measurable_const (heval.sub hleft)
    · change MeasurableSet {p : D 1 ℝ × (ℕ → unitInterval) | ∃ n, e n p.1 = s p.1}
      have hset : {p : D 1 ℝ × (ℕ → unitInterval) | ∃ n, e n p.1 = s p.1} =
          ⋃ n, {p : D 1 ℝ × (ℕ → unitInterval) | e n p.1 = s p.1} := by
        ext p
        simp
      rw [hset]
      exact MeasurableSet.iUnion fun n =>
        measurableSet_eq_fun ((he n).comp measurable_fst) (hs.comp measurable_fst)
  change Measurable (fun p => if hp : p ∈ A then p.2 (Nat.find hp.2) else 0)
  apply Measurable.dite (s := A) (f := fun p : A => p.1.2 (Nat.find p.property.2))
    (g := fun _ : (Aᶜ : Set (D 1 ℝ × (ℕ → unitInterval))) =>
      (0 : unitInterval)) ?_ measurable_const hA
  apply Measurable.find (fun n =>
    (measurable_pi_apply n).comp (measurable_snd.comp measurable_subtype_coe))
  · intro n
    exact measurableSet_eq_fun ((he n).comp (measurable_fst.comp measurable_subtype_coe))
      (hs.comp (measurable_fst.comp measurable_subtype_coe))

/-- For a fixed path, independent uniform labels at positive jumps and deterministic zero labels
elsewhere. -/
noncomputable def jumpLabelMeasure (Z : D 1 ℝ) : Measure (unitInterval → unitInterval) :=
  Measure.infinitePi fun u => if 0 < pathJump Z u then volume else Measure.dirac 0

/-- The intrinsic fixed-path jump-label measure is a probability measure. -/
instance isProbabilityMeasure_jumpLabelMeasure (Z : D 1 ℝ) :
    IsProbabilityMeasure (jumpLabelMeasure Z) := by
  unfold jumpLabelMeasure
  infer_instance

/-- The finite-cylinder formula for the intrinsic label law. -/
theorem jumpLabelMeasure_pi (Z : D 1 ℝ) {s : Finset unitInterval}
    {t : unitInterval → Set unitInterval} (ht : ∀ u ∈ s, MeasurableSet (t u)) :
    jumpLabelMeasure Z (Set.pi s t) =
      ∏ u ∈ s, (if 0 < pathJump Z u then volume else Measure.dirac 0) (t u) := by
  exact Measure.infinitePi_pi _ ht

private lemma measurable_seqJumpLabellingOf_fixed (e : ℕ → D 1 ℝ → unitInterval)
    (Z : D 1 ℝ) : Measurable (seqJumpLabellingOf e Z) := by
  classical
  apply Measurable.of_eval
  intro u
  by_cases h : 0 < pathJump Z u ∧ ∃ n, e n Z = u
  · simp only [seqJumpLabellingOf, h]
    exact measurable_pi_apply _
  · simp [seqJumpLabellingOf, h]

/-- At a fixed regular path, decorated compact coding is measurable in sequence-space labels. -/
theorem measurable_triangulatedCompacts_seqJumpLabelling (Z : D 1 ℝ)
    (hZ0 : Z 0 = 0) (hZ1 : Z 1 = 0)
    (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t) (hdense : DenseJumpTimes Z)
    (hmin : DistinctIntervalMinima Z) (hafter : DropsAfterPositiveJump Z)
    (hbefore : DropsBeforePositiveJump Z) (hlocal : JumpsBeforeLocalMinimum Z) :
    @Measurable (ℕ → unitInterval) (NonemptyCompacts ClosedDisk) _ (borel _)
      (fun ω => triangulatedCompacts Z (seqJumpLabelling Z ω)) := by
  exact (measurable_triangulatedCompacts Z hZ0 hZ1 hZpos hjump hdense hmin hafter hbefore
    hlocal).comp (measurable_seqJumpLabellingOf_fixed unitJumpTimeCover Z)

/-- Any cover of the positive jumps transports independent sequence-space uniforms to the intrinsic
jump-label law. No measurability of the cover is required because the path is fixed. -/
theorem map_seqJumpLabellingOf_eq (e : ℕ → D 1 ℝ → unitInterval) (Z : D 1 ℝ)
    (hcover : ∀ u, 0 < pathJump Z u → ∃ n, e n Z = u) :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).map
      (seqJumpLabellingOf e Z) = jumpLabelMeasure Z := by
  classical
  let f : unitInterval → ℕ := fun u =>
    if hu : 0 < pathJump Z u then Nat.find (hcover u hu) else 0
  have hlabel (ω : ℕ → unitInterval) {u : unitInterval} (hu : 0 < pathJump Z u) :
      seqJumpLabellingOf e Z ω u = ω (f u) := by
    simp [seqJumpLabellingOf, hu, hcover u hu, f]
  have hf_inj {u v : unitInterval} (hu : 0 < pathJump Z u) (hv : 0 < pathJump Z v)
      (huv : f u = f v) : u = v := by
    have hu' := Nat.find_spec (hcover u hu)
    have hv' := Nat.find_spec (hcover v hv)
    have hfind : Nat.find (hcover u hu) = Nat.find (hcover v hv) := by
      simpa [f, hu, hv] using huv
    rw [← hu', ← hv', hfind]
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply (measurable_seqJumpLabellingOf_fixed e Z)
    (MeasurableSet.pi s.countable_toSet fun u _ => ht u)]
  by_cases hzero : ∀ u ∈ s, ¬ 0 < pathJump Z u → (0 : unitInterval) ∈ t u
  · let j : Finset unitInterval := s.filter fun u => 0 < pathJump Z u
    have hjpos {u : unitInterval} (hu : u ∈ j) : 0 < pathJump Z u :=
      (Finset.mem_filter.mp hu).2
    have hsplit : seqJumpLabellingOf e Z ⁻¹' Set.pi s t =
        seqJumpLabellingOf e Z ⁻¹' Set.pi j t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      constructor
      · intro h u hu
        exact h u (Finset.filter_subset _ _ hu)
      · intro h u hu
        by_cases hju : 0 < pathJump Z u
        · exact h u (Finset.mem_filter.mpr ⟨hu, hju⟩)
        · simpa [seqJumpLabellingOf, hju] using hzero u hu hju
    rw [hsplit]
    have hprod : ∏ u ∈ j, (if 0 < pathJump Z u then volume else Measure.dirac 0) (t u) =
        ∏ u ∈ s, (if 0 < pathJump Z u then volume else Measure.dirac 0) (t u) := by
      apply Finset.prod_subset (Finset.filter_subset _ _)
      intro u hus huj
      have hju : ¬ 0 < pathJump Z u := by
        intro hpos
        exact huj (Finset.mem_filter.mpr ⟨hus, hpos⟩)
      simp [hju, Measure.dirac_apply_of_mem (hzero u hus hju)]
    rw [← hprod]
    have hcoord : ∏ u ∈ j, (if 0 < pathJump Z u then volume else Measure.dirac 0) (t u) =
        ∏ u ∈ j, volume (t u) := by
      apply Finset.prod_congr rfl
      intro u hu
      simp [hjpos hu]
    rw [hcoord]
    let r : Finset ℕ := j.image f
    let A : ℕ → Set unitInterval := fun n =>
      if hn : ∃ v ∈ j, f v = n then t hn.choose else Set.univ
    have hAmeas (n : ℕ) : MeasurableSet (A n) := by
      unfold A
      split_ifs with hn
      · exact ht hn.choose
      · exact MeasurableSet.univ
    have hchoose {u : unitInterval} (hu : u ∈ j)
        (hn : ∃ v ∈ j, f v = f u) : hn.choose = u := by
      apply hf_inj (hjpos hn.choose_spec.1) (hjpos hu)
      exact hn.choose_spec.2
    have hA {u : unitInterval} (hu : u ∈ j) : A (f u) = t u := by
      have hn : ∃ v ∈ j, f v = f u := ⟨u, hu, rfl⟩
      change (if hn' : ∃ v ∈ j, f v = f u then t hn'.choose else Set.univ) = t u
      rw [dite_eq_left hn, hchoose hu hn]
    have hpre : seqJumpLabellingOf e Z ⁻¹' Set.pi j t =
        Set.pi r A := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      constructor
      · intro h n hn
        obtain ⟨u, hu, huf⟩ := Finset.mem_image.mp hn
        rw [← huf, hA hu]
        have hval := h u hu
        rwa [hlabel ω (hjpos hu)] at hval
      · intro h u hu
        have hval := h (f u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
        rw [hA hu] at hval
        rwa [hlabel ω (hjpos hu)]
    rw [hpre, Measure.infinitePi_pi _ (fun n _ => hAmeas n)]
    have himage : ∏ n ∈ r, volume (A n) = ∏ u ∈ j, volume (t u) := by
      unfold r
      calc
        ∏ n ∈ j.image f, volume (A n) = ∏ u ∈ j, volume (A (f u)) := by
          apply Finset.prod_image
          intro u hu v hv huv
          exact hf_inj (hjpos hu) (hjpos hv) huv
        _ = ∏ u ∈ j, volume (t u) := by
          apply Finset.prod_congr rfl
          intro u hu
          rw [hA hu]
    rw [himage]
  · push Not at hzero
    obtain ⟨u, hu, hjump, hmem⟩ := hzero
    have hempty : seqJumpLabellingOf e Z ⁻¹' Set.pi s t = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.notMem_empty, iff_false]
      intro h
      have hval := h u hu
      have hnot : ¬ (0 < pathJump Z u ∧ ∃ n, e n Z = u) := fun h' => (not_lt_of_ge hjump) h'.1
      simp only [seqJumpLabellingOf, dite_eq_right hnot] at hval
      exact hmem hval
    rw [hempty, measure_empty]
    symm
    apply Finset.prod_eq_zero hu
    simp [not_lt_of_ge hjump, hmem]

/-- Reindexing a cover by any permutation of `ℕ` preserves the transported label law; the covering
hypothesis remains on `e`. -/
theorem map_seqJumpLabellingOf_eq_comp_perm (e : ℕ → D 1 ℝ → unitInterval) (Z : D 1 ℝ)
    (hcover : ∀ u, 0 < pathJump Z u → ∃ n, e n Z = u) (σ : ℕ ≃ ℕ) :
    (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).map
      (seqJumpLabellingOf (fun n => e (σ n)) Z) = jumpLabelMeasure Z := by
  apply map_seqJumpLabellingOf_eq
  intro u hu
  obtain ⟨n, hn⟩ := hcover u hu
  exact ⟨σ.symm n, by simpa using hn⟩

/-- The infimum over a fixed real window is measurable in the path; empty and reversed windows have
the constant value `0`. -/
theorem measurable_cadlagWindowInf (a b : ℝ) :
    Measurable (fun Z : D 1 ℝ => cadlagWindowInf Z a b) := by
  let J : Set unitInterval := {t | (t : ℝ) ∈ Set.Icc a b}
  have hJ : J.OrdConnected := by
    constructor
    intro x hx y hy z hz
    change a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b
    have hxz : (x : ℝ) ≤ z := by exact_mod_cast hz.1
    have hzy : (z : ℝ) ≤ y := by exact_mod_cast hz.2
    exact ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  have heq (Z : D 1 ℝ) : cadlagWindowInf Z a b = ⨅ t : J, Z t := by
    rw [cadlagWindowInf, BGW.Skorokhod.unitWindowInf, iInf]
    congr 1
    exact Set.image_eq_range _ _
  simp_rw [heq]
  exact measurable_iInf_eval hJ

/-- Every local-minimum value belongs to the countable family of rational-window infima, including
local minima at subtype endpoints. -/
theorem exists_rat_window_of_isLocalMin (Z : D 1 ℝ) {t : unitInterval}
    (ht : IsLocalMin Z t) : ∃ a b : ℚ, Z t = cadlagWindowInf Z (a : ℝ) (b : ℝ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨a, haε, hat⟩ := exists_rat_btwn (sub_lt_self (t : ℝ) hε)
  obtain ⟨b, htb, hbε⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
  refine ⟨a, b, le_antisymm ?_ (cadlagWindowInf_le Z ⟨hat.le, htb.le⟩)⟩
  apply le_cadlagWindowInf Z ⟨t, hat.le, htb.le⟩
  intro r hr
  apply hball
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith [haε, hat, htb, hbε, hr.1, hr.2]

private noncomputable def badJumpLabel (e : ℕ → D 1 ℝ → unitInterval)
    (Z : D 1 ℝ) (n : ℕ) (a b : ℚ) : ℝ :=
  (Z (e n Z) - cadlagWindowInf Z (a : ℝ) (b : ℝ)) / pathJump Z (e n Z)

private lemma ae_coe_ne_volume (c : ℝ) :
    ∀ᵐ x : unitInterval ∂volume, (x : ℝ) ≠ c := by
  by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
  · let x₀ : unitInterval := ⟨c, hc⟩
    filter_upwards [Measure.ae_ne volume x₀] with x hx hxc
    exact hx (Subtype.ext hxc)
  · filter_upwards [] with x hxc
    apply hc
    rw [← hxc]
    exact x.property

private lemma ae_eval_coe_ne (n : ℕ) (c : ℝ) :
    ∀ᵐ ω : ℕ → unitInterval ∂
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      (ω n : ℝ) ≠ c := by
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ => (volume : Measure unitInterval)) n).quasiMeasurePreserving.ae
      (ae_coe_ne_volume c)

private lemma measurable_badJumpLabel {e : ℕ → D 1 ℝ → unitInterval}
    (he : ∀ n, Measurable (e n)) (n : ℕ) (a b : ℚ) :
    Measurable (fun Z : D 1 ℝ => badJumpLabel e Z n a b) := by
  have hu : Measurable (e n) := he n
  have hval : Measurable (fun Z : D 1 ℝ => Z (e n Z)) :=
    measurable_eval₂.comp (measurable_id.prodMk hu)
  have hleft : Measurable (fun Z : D 1 ℝ => Function.leftLim Z (e n Z)) :=
    measurable_unitLeftLim.comp (measurable_id.prodMk hu)
  exact (hval.sub (measurable_cadlagWindowInf (a : ℝ) (b : ℝ))).div (hval.sub hleft)

/-- Almost surely under a path law and independent sequence-space uniforms, no special vertex of a
positive jump is a local-minimum time. The probability-measure assumption is kept for the
source-facing interface (`P` is a path law); the proof does not use it. -/
/- Implementation: use a measurable countable superset of the bad event, rather than applying
`Measure.prod_apply` directly to a potentially nonmeasurable bad set. -/
@[nolint unusedArguments]
theorem ae_not_isLocalMin_jumpLabelPoint (P : Measure (D 1 ℝ)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ Z : D 1 ℝ ∂P,
      Z 1 = 0 ∧ (∀ t, 0 < t → t < 1 → 0 < Z t) ∧
      ∀ t, Function.leftLim Z t ≤ Z t) :
    ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂P.prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      ∀ u, 0 < pathJump p.1 u →
        ¬ IsLocalMin p.1 (jumpLabelPoint p.1 u (seqJumpLabelling p.1 p.2 u)) := by
  let A : ℕ → ℚ → ℚ → Set (D 1 ℝ × (ℕ → unitInterval)) := fun n a b =>
    {p | (p.2 n : ℝ) = badJumpLabel unitJumpTimeCover p.1 n a b}
  have hAmeas (n : ℕ) (a b : ℚ) : MeasurableSet (A n a b) := by
    exact measurableSet_eq_fun
      (measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd))
      ((measurable_badJumpLabel unitJumpTimeCover_spec.1 n a b).comp measurable_fst)
  have hAae (n : ℕ) (a b : ℚ) : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂P.prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)), p ∉ A n a b := by
    apply (Measure.ae_prod_iff_ae_ae (hAmeas n a b).compl).mpr
    exact Eventually.of_forall fun Z => ae_eval_coe_ne n (badJumpLabel unitJumpTimeCover Z n a b)
  have hAll : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂P.prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      ∀ n a b, p ∉ A n a b := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro a
    rw [ae_all_iff]
    intro b
    exact hAae n a b
  have hPath : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂P.prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      p.1 1 = 0 ∧ (∀ t, 0 < t → t < 1 → 0 < p.1 t) ∧
        ∀ t, Function.leftLim p.1 t ≤ p.1 t :=
    Measure.quasiMeasurePreserving_fst.ae hP
  filter_upwards [hPath, hAll] with p hp hne
  intro u hu hmin
  have hnonzero : p.1 u ≠ Function.leftLim p.1 u := by
    intro heq
    have : pathJump p.1 u = 0 := by simp [pathJump, heq]
    linarith
  have hex : ∃ n, unitJumpTimeCover n p.1 = u :=
    unitJumpTimeCover_spec.2 p.1 u hnonzero
  let h : 0 < pathJump p.1 u ∧ ∃ n, unitJumpTimeCover n p.1 = u := ⟨hu, hex⟩
  let n := Nat.find h.2
  have hn : unitJumpTimeCover n p.1 = u := Nat.find_spec h.2
  have hlabel : seqJumpLabelling p.1 p.2 u = p.2 n := by
    simp [seqJumpLabelling, seqJumpLabellingOf, h, n]
  obtain ⟨a, b, hab⟩ := exists_rat_window_of_isLocalMin p.1 hmin
  have hlevel := jumpLabelPoint_hit p.1 hp.1 hp.2.1 hp.2.2 u
    (seqJumpLabelling p.1 p.2 u)
  rw [hlabel] at hlevel hab
  have hcoe : (p.2 n : ℝ) = badJumpLabel unitJumpTimeCover p.1 n a b := by
    apply (eq_div_iff (ne_of_gt (by simpa [hn, pathJump] using hu))).mpr
    rw [hn]
    change (p.2 n : ℝ) * (p.1 u - Function.leftLim p.1 u) =
      p.1 u - cadlagWindowInf p.1 (a : ℝ) (b : ℝ)
    rw [← hab, hlevel]
    ring
  exact hne n a b hcoe

private noncomputable def approxSeqJumpChordFamily (e : ℕ → D 1 ℝ → unitInterval)
    (N : ℕ) (p : D 1 ℝ × (ℕ → unitInterval)) (i : UniformJumpChordIndex) :
    unitInterval × unitInterval :=
  let turn : Bool → (unitInterval × unitInterval) → unitInterval × unitInterval :=
    fun b q => if b then Prod.swap q else q
  match i with
  | .inl q => Set.projIcc 0 1 zero_le_one (q : ℝ) |> fun t => (t, t)
  | .inr (.inl (n, b)) =>
      let u := unitJumpTimeCover n p.1
      turn b (CodedRangeMeasurableJoint.specialPointApprox N (p.1, u, 0),
        CodedRangeMeasurableJoint.specialPointApprox N (p.1, u, 1))
  | .inr (.inr (n, q, b)) =>
      let u := unitJumpTimeCover n p.1
      turn b (CodedRangeMeasurableJoint.specialPointApprox N
          (p.1, u, seqJumpLabellingOf e p.1 p.2 u),
        CodedRangeMeasurableJoint.specialPointApprox N
          (p.1, u, Set.projIcc 0 1 zero_le_one (q : ℝ)))

private theorem measurable_approxSeqJumpChordFamily {e : ℕ → D 1 ℝ → unitInterval}
    (he : ∀ n, Measurable (e n)) (N : ℕ) (i : UniformJumpChordIndex) :
    Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) => approxSeqJumpChordFamily e N p i) := by
  have hspec (u : D 1 ℝ → unitInterval) (hu : Measurable u)
      (x : D 1 ℝ × (ℕ → unitInterval) → unitInterval) (hx : Measurable x) :
      Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) =>
        CodedRangeMeasurableJoint.specialPointApprox N (p.1, u p.1, x p)) := by
    apply CodedRangeMeasurableJoint.measurable_specialPointApprox N |>.comp
    exact measurable_fst.prodMk ((hu.comp measurable_fst).prodMk hx)
  rcases i with q | ⟨n, b⟩ | ⟨n, q, b⟩
  · exact measurable_const
  · let u := unitJumpTimeCover n
    have hu := unitJumpTimeCover_spec.1 n
    have h₀ := hspec u hu (fun _ => 0) measurable_const
    have h₁ := hspec u hu (fun _ => 1) measurable_const
    cases b
    · exact h₀.prodMk h₁
    · exact h₁.prodMk h₀
  · let u := unitJumpTimeCover n
    have hu := unitJumpTimeCover_spec.1 n
    have hx : Measurable (fun p : D 1 ℝ × (ℕ → unitInterval) =>
        seqJumpLabellingOf e p.1 p.2 (unitJumpTimeCover n p.1)) :=
      measurable_seqJumpLabelling_apply he hu
    have h₁ := hspec u hu _ hx
    have h₂ := hspec u hu (fun _ => Set.projIcc 0 1 zero_le_one (q : ℝ)) measurable_const
    cases b
    · exact h₁.prodMk h₂
    · exact h₂.prodMk h₁

private theorem dist_approxSeqJumpChordFamily_le {e : ℕ → D 1 ℝ → unitInterval}
    (Z : D 1 ℝ) (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (ω : ℕ → unitInterval) (N : ℕ)
    (i : UniformJumpChordIndex) :
    dist (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) i)
      (approxSeqJumpChordFamily e N (Z, ω) i) ≤ 1 / (N + 1 : ℕ) := by
  have herr (u x : unitInterval) :
      dist (jumpLabelPoint Z u x) (CodedRangeMeasurableJoint.specialPointApprox N (Z, u, x)) ≤
        1 / (N + 1 : ℕ) :=
    by rw [dist_comm]; exact CodedRangeMeasurableJoint.dist_specialPointApprox_le Z hZ1 hZpos hjump hbefore u x N
  rcases i with q | ⟨n, b⟩ | ⟨n, q, b⟩
  · simp [uniformJumpChordFamily, approxSeqJumpChordFamily]
    positivity
  · cases b <;> simp only [uniformJumpChordFamily, approxSeqJumpChordFamily, Bool.false_eq_true,
      ↓reduceIte, Prod.swap_prod_mk, Prod.dist_eq] <;>
      exact max_le (herr _ _) (herr _ _)
  · cases b <;> simp only [uniformJumpChordFamily, approxSeqJumpChordFamily, Bool.false_eq_true,
      ↓reduceIte, Prod.swap_prod_mk, Prod.dist_eq] <;>
      exact max_le (herr _ _) (herr _ _)

private theorem tendsto_approxSeqJumpChordFamily {e : ℕ → D 1 ℝ → unitInterval}
    (Z : D 1 ℝ) (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (ω : ℕ → unitInterval)
    (i : UniformJumpChordIndex) :
    Tendsto (fun N => approxSeqJumpChordFamily e N (Z, ω) i) atTop
      (𝓝 (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) i)) := by
  apply tendsto_const_nhds.congr_dist
  have hdist (N : ℕ) : dist (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) i)
      (approxSeqJumpChordFamily e N (Z, ω) i) ≤ 1 / ((N : ℝ) + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      dist_approxSeqJumpChordFamily_le Z hZ1 hZpos hjump hbefore ω N i
  exact squeeze_zero (fun _ => dist_nonneg) hdist tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_codedRange_approxSeqJumpChordFamily {e : ℕ → D 1 ℝ → unitInterval}
    (Z : D 1 ℝ) (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (ω : ℕ → unitInterval) :
    Tendsto (fun N => codedCompactsOfRelation (range (approxSeqJumpChordFamily e N (Z, ω))))
      atTop (𝓝 (codedCompactsOfRelation
        (closure (range (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω)))))) := by
  apply tendsto_codedCompactsOfRelation
    (fun N => range (approxSeqJumpChordFamily e N (Z, ω)))
    (closure (range (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω))))
  · intro p hp ε hε
    obtain ⟨r, hr, hpr⟩ := Metric.mem_closure_iff.mp hp (ε / 2) (half_pos hε)
    obtain ⟨i, rfl⟩ := hr
    filter_upwards [(tendsto_approxSeqJumpChordFamily (e := e) Z hZ1 hZpos hjump hbefore
      ω i).eventually
      (Metric.ball_mem_nhds _ (half_pos hε))] with N hN
    rw [dist_comm] at hN
    refine ⟨approxSeqJumpChordFamily e N (Z, ω) i, ⟨i, rfl⟩, ?_⟩
    calc
      dist p (approxSeqJumpChordFamily e N (Z, ω) i) ≤
          dist p (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) i) +
            dist (uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) i)
              (approxSeqJumpChordFamily e N (Z, ω) i) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hpr hN
      _ = ε := add_halves ε
  · rintro p ⟨φ, hφ, q, hq, hq_lim⟩
    choose i hi using hq
    let r : ℕ → unitInterval × unitInterval := fun n =>
      uniformJumpChordFamily Z (seqJumpLabellingOf e Z ω) (i n)
    have hr : Tendsto r atTop (𝓝 p) := by
      apply hq_lim.congr_dist
      have hdist (n : ℕ) : dist (q n) (r n) ≤ 1 / ((φ n : ℝ) + 1) := by
        rw [← hi n]
        simpa only [r, Nat.cast_add, Nat.cast_one, dist_comm] using
          dist_approxSeqJumpChordFamily_le Z hZ1 hZpos hjump hbefore ω (φ n) (i n)
      exact squeeze_zero (fun _ => dist_nonneg) hdist
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    exact mem_closure_iff_seq_limit.mpr ⟨r, fun n => ⟨i n, rfl⟩, hr⟩

/-- Joint a.e. measurability of decorated compact coding on the path/sequence product whenever the
path law almost surely supplies the required excursion and regularity hypotheses. -/
theorem aemeasurable_triangulatedCompacts_prod (P : Measure (D 1 ℝ))
    {e : ℕ → D 1 ℝ → unitInterval} (he : ∀ n, Measurable (e n))
    (hP : ∀ᵐ Z : D 1 ℝ ∂P,
      Z 0 = 0 ∧ Z 1 = 0 ∧ (∀ t, 0 < t → t < 1 → 0 < Z t) ∧
      (∀ t, Function.leftLim Z t ≤ Z t) ∧ DenseJumpTimes Z ∧
      DistinctIntervalMinima Z ∧ DropsAfterPositiveJump Z ∧
      DropsBeforePositiveJump Z ∧ JumpsBeforeLocalMinimum Z) :
    @AEMeasurable (D 1 ℝ × (ℕ → unitInterval)) (NonemptyCompacts ClosedDisk)
      (borel (NonemptyCompacts ClosedDisk)) _
      (fun p => triangulatedCompacts p.1 (seqJumpLabellingOf e p.1 p.2))
      (P.prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))) := by
  let _ : MeasurableSpace (NonemptyCompacts ClosedDisk) := borel _
  let _ : BorelSpace (NonemptyCompacts ClosedDisk) := ⟨rfl⟩
  let F : ℕ → (D 1 ℝ × (ℕ → unitInterval)) → NonemptyCompacts ClosedDisk := fun N p =>
    codedCompactsOfRelation (range (approxSeqJumpChordFamily e N p))
  apply aemeasurable_of_tendsto_metrizable_ae' (f := F)
  · intro N
    exact (measurable_codedRange (fun i => measurable_approxSeqJumpChordFamily he N i)).aemeasurable
  · have hPath : ∀ᵐ p : D 1 ℝ × (ℕ → unitInterval) ∂P.prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
        p.1 0 = 0 ∧ p.1 1 = 0 ∧ (∀ t, 0 < t → t < 1 → 0 < p.1 t) ∧
        (∀ t, Function.leftLim p.1 t ≤ p.1 t) ∧ DenseJumpTimes p.1 ∧
        DistinctIntervalMinima p.1 ∧ DropsAfterPositiveJump p.1 ∧
        DropsBeforePositiveJump p.1 ∧ JumpsBeforeLocalMinimum p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hP
    filter_upwards [hPath] with p hp
    rcases hp with ⟨h0, h1, hpos, hjump, hdense, hmin, hafter, hbefore, hlocal⟩
    have hlim := tendsto_codedRange_approxSeqJumpChordFamily (e := e)
      p.1 h1 hpos hjump hbefore p.2
    rw [CodedRangeMeasurable.codedCompactsOfRelation_closure_aux,
      ← triangulatedCompacts_eq_codedRange_uniformJumpChordFamily p.1
        h0 h1 hpos hjump hdense hmin hafter hbefore hlocal] at hlim
    exact hlim

end

end BGW.Laminations
