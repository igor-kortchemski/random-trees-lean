/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
public import BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
import all BGW.BranchingRandomWalk.FiniteExplorationFactorizationAux
import Mathlib.Probability.ConditionalProbability

/-!
# Finite exploration of the zero-start strict lower line

On a fixed finite interior, the line observation uses only the revealed
coordinates. The specified endpoint subtrees have disjoint coordinates from that
interior and from each other, so the shared factorization of
`FiniteExplorationFactorizationAux` gives their joint law with the interior coordinates.
-/

public section

noncomputable section

open BGW.LocallyFinite Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess

private theorem strictAncestor_congr {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) :
    (Present (tree ω) u ↔ Present (tree η) u) ∧ ∀ x, position x ω u = position x η u := by
  induction u generalizing ω η with
  | nil => simp
  | cons j u ih =>
    have hroot : ω [] = η [] := h 0 (by simp)
    have hsub := ih (ω := subfield ω j) (η := subfield η j)
      (fun k hk => h (k + 1) (Nat.succ_lt_succ hk))
    constructor
    · simp only [present_cons, degree_tree, hroot]
      by_cases hj : 1 ≤ j ∧ j ≤ (η []).1
      · have hj' : 1 ≤ j ∧ j ≤ (ω []).1 := hroot ▸ hj
        rw [child_tree_eq _ hj, child_tree_eq _ hj']
        exact and_congr_right fun _ => and_congr_right fun _ => hsub.1
      · tauto
    · intro x
      simp only [position_cons, hroot]
      exact hsub.2 _

private theorem prefix_position_congr {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) (k : ℕ) :
    position 0 ω (u.take k) = position 0 η (u.take k) := by
  apply (strictAncestor_congr _ ?_).2
  intro j hj
  rw [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (hj.le.trans (Nat.min_le_left _ _))]
  exact h j (hj.trans_le (Nat.min_le_right _ _))

private theorem strictAncestor_degree_pos {ω : ReproductionField} {u : Address}
    (hu : Present (tree ω) u) {k : ℕ} (hk : k < u.length) :
    0 < (ω (u.take k)).1 := by
  induction u generalizing ω k with
  | nil => simp at hk
  | cons j u ih =>
    rw [present_cons, degree_tree] at hu
    obtain ⟨hj, hj', hp⟩ := hu
    cases k with
    | zero => exact lt_of_lt_of_le (Nat.zero_lt_of_lt hj) hj'
    | succ k =>
      rw [child_tree_eq _ ⟨hj, hj'⟩] at hp
      exact ih hp (Nat.lt_of_succ_lt_succ hk)

private theorem present_take {T : Tree} {u : Address} (hu : Present T u) (k : ℕ) :
    Present T (u.take k) := by
  induction k generalizing T u with
  | zero => simp
  | succ k ih =>
    cases u with
    | nil => simp
    | cons j u =>
      change Present T (j :: u.take k)
      rw [present_cons] at hu ⊢
      exact ⟨hu.1, hu.2.1, ih hu.2.2⟩

open scoped Classical in
/-- Truncating a field to the interior of its first lower line preserves that line. -/
theorem stoppedLine_zero_mask (ω : ReproductionField) :
    let η : ReproductionField := fun u =>
      if Present (tree ω) u ∧ (∀ k ≤ u.length, 0 ≤ position 0 ω (u.take k))
      then ω u else (0, fun _ => 0)
    criticalStoppedLine 0 η = criticalStoppedLine 0 ω := by
  classical
  intro η
  ext u
  simp only [criticalStoppedLine, Set.mem_ofPred_eq, neg_zero]
  constructor
  · rintro ⟨hp, hkeep, hbelow⟩
    have heq (k : ℕ) (hk : k < u.length) : η (u.take k) = ω (u.take k) := by
      by_contra hne
      have hpos := strictAncestor_degree_pos hp hk
      by_cases h : Present (tree ω) (u.take k) ∧
          (∀ j ≤ (u.take k).length, 0 ≤ position 0 ω ((u.take k).take j))
      · exact hne (ite_eq_left h)
      · simp only [η, ite_eq_right h, lt_self_iff_false] at hpos
    exact ⟨(strictAncestor_congr u heq).1.mp hp,
      fun k hk => prefix_position_congr u heq k ▸ hkeep k hk,
      (strictAncestor_congr u heq).2 0 ▸ hbelow⟩
  · rintro ⟨hp, hkeep, hbelow⟩
    have heq (k : ℕ) (hk : k < u.length) : ω (u.take k) = η (u.take k) := by
      symm
      apply ite_eq_left
      refine ⟨present_take hp k, fun j hj => ?_⟩
      rw [List.length_take_of_le hk.le] at hj
      rw [List.take_take, min_eq_left hj]
      exact hkeep j (hj.trans_lt hk)
    exact ⟨(strictAncestor_congr u heq).1.mp hp,
      fun k hk => prefix_position_congr u heq k ▸ hkeep k hk,
      (strictAncestor_congr u heq).2 0 ▸ hbelow⟩

/-- The zero-start stopped line is measurable as a random set of addresses. -/
theorem measurable_stoppedLine_zero : Measurable (criticalStoppedLine 0) := by
  apply Measurable.of_mem
  intro u
  apply measurableSet_setOfPred.mp
  have hp : MeasurableSet {ω : ReproductionField | Present (tree ω) u} :=
    (measurableSet_present u).preimage measurable_tree
  have hkeep : MeasurableSet {ω : ReproductionField |
      ∀ k < u.length, 0 ≤ position 0 ω (u.take k)} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun k => .iInter fun _ =>
      measurableSet_le measurable_const (measurable_position 0 (u.take k))
  have hbelow := measurableSet_lt (measurable_position 0 u) (measurable_const (a := (0 : ℝ)))
  change MeasurableSet {ω : ReproductionField | Present (tree ω) u ∧
    (∀ k < u.length, -0 ≤ position 0 ω (u.take k)) ∧ position 0 ω u < -0}
  simpa only [neg_zero, Set.ofPred_and] using hp.inter (hkeep.inter hbelow)

/-- Addresses whose litters are read before the first strict lower line. -/
@[expose] def firstLineInterior (ω : ReproductionField) : Set Address :=
  {u | Present (tree ω) u ∧ ∀ k ≤ u.length, 0 ≤ position 0 ω (u.take k)}

open scoped Classical in
/-- The line and the reproduction coordinates read in its interior. -/
@[expose] def firstLineObservation (ω : ReproductionField) : Set Address × ReproductionField :=
  (criticalStoppedLine 0 ω, fun u =>
    if u ∈ firstLineInterior ω then ω u else (0, fun _ => 0))

open scoped Classical in
/-- The fields rooted at specified endpoints, including reproduction at each endpoint. -/
@[expose] def firstLineFreshFields {ι : Type*} (roots : ι → Address) (ω : ReproductionField) :
    ι → ReproductionField :=
  fun j =>
    if roots j ∈ criticalStoppedLine 0 ω then criticalDescendantField ω (roots j)
    else fun _ => (0, fun _ => 0)

private theorem interior_take {ω : ReproductionField} {u : Address}
    (hu : u ∈ firstLineInterior ω) (k : ℕ) : u.take k ∈ firstLineInterior ω := by
  refine ⟨present_take hu.1 k, fun j hj => ?_⟩
  rw [List.length_take] at hj
  rw [List.take_take, Nat.min_eq_left (hj.trans (Nat.min_le_left _ _))]
  exact hu.2 _ (hj.trans (Nat.min_le_right _ _))

private theorem interior_congr {ω η : ReproductionField} (u : Address)
    (h : ∀ k < u.length, ω (u.take k) = η (u.take k)) :
    u ∈ firstLineInterior ω ↔ u ∈ firstLineInterior η := by
  change (Present (tree ω) u ∧ _) ↔ (Present (tree η) u ∧ _)
  simp only [(strictAncestor_congr u h).1, prefix_position_congr u h]

private theorem measurableSet_interior_mem (u : Address) :
    MeasurableSet {ω | u ∈ firstLineInterior ω} := by
  refine ((measurableSet_present u).preimage measurable_tree).inter ?_
  change MeasurableSet {ω : ReproductionField | ∀ k ≤ u.length, 0 ≤ position 0 ω (u.take k)}
  simp only [Set.ofPred_forall]
  exact .iInter fun k => .iInter fun _ =>
    measurableSet_le measurable_const (measurable_position 0 (u.take k))

/-- The line and the masked exploration are jointly measurable. -/
theorem measurable_firstLineObservation : Measurable firstLineObservation := by
  classical
  exact measurable_stoppedLine_zero.prodMk (Measurable.of_eval fun u =>
    Measurable.ite (measurableSet_interior_mem u) (measurable_pi_apply u) measurable_const)

/-- The endpoint fields are measurable in the original field. -/
theorem measurable_firstLineFreshFields {ι : Type*} (roots : ι → Address) :
    Measurable (firstLineFreshFields roots) := by
  classical
  apply Measurable.of_eval
  intro j
  exact Measurable.ite ((measurableSet_mem (roots j)).preimage measurable_stoppedLine_zero)
    (Measurable.of_eval fun v => by
      simpa only [criticalDescendantField_apply] using measurable_pi_apply (roots j ++ v))
    measurable_const

private def interiorCell (I : Finset Address) : Set ReproductionField :=
  {ω | firstLineInterior ω = ↑I}

private def readInterior (I : Finset Address) (ω : ReproductionField) :
    ↥(I : Set Address) → Reproduction := fun u => ω u

open scoped Classical in
private def fillInterior (I : Finset Address) (ξ : ↥(I : Set Address) → Reproduction) :
    ReproductionField := fun u => if h : u ∈ I then ξ ⟨u, h⟩ else (0, fun _ => 0)

private theorem measurable_fillInterior (I : Finset Address) : Measurable (fillInterior I) := by
  classical
  apply Measurable.of_eval
  intro u
  by_cases h : u ∈ I
  · simpa only [fillInterior, dite_eq_left h] using
      measurable_pi_apply (⟨u, h⟩ : (I : Set Address))
  · simp only [fillInterior, dite_eq_right h]
    exact measurable_const

private theorem interiorCell_congr {I : Finset Address} {ω η : ReproductionField}
    (h : readInterior I ω = readInterior I η) (hω : ω ∈ interiorCell I) :
    η ∈ interiorCell I := by
  have hi (u : Address) : u ∈ firstLineInterior ω ↔ u ∈ I := Set.ext_iff.mp hω u
  have ha (u : Address) : u ∈ firstLineInterior ω ↔ u ∈ firstLineInterior η := by
    induction u using WellFounded.induction (measure List.length).wf with
    | h u ih =>
      constructor
      · intro hu
        apply (interior_congr u ?_).mp hu
        intro k _
        exact congrFun h ⟨u.take k, (hi _).mp (interior_take hu k)⟩
      · intro hu
        apply (interior_congr u ?_).mpr hu
        intro k hk
        have hl : (u.take k).length < u.length := by rwa [List.length_take_of_le hk.le]
        have hp := (ih (u.take k) hl).mpr (interior_take hu k)
        exact congrFun h ⟨u.take k, (hi _).mp hp⟩
  exact Set.ext fun u => (ha u).symm.trans (hi u)

private theorem measurableSet_interiorCell (I : Finset Address) :
    MeasurableSet (interiorCell I) := by
  classical
  rw [show interiorCell I = ⋂ u : Address,
    if u ∈ I then {ω | u ∈ firstLineInterior ω} else {ω | u ∈ firstLineInterior ω}ᶜ by
      ext ω
      simp only [interiorCell, Set.mem_ofPred_eq, Set.ext_iff, Finset.mem_coe, Set.mem_iInter]
      apply forall_congr'
      intro u
      by_cases h : u ∈ I <;> simp [h]]
  apply MeasurableSet.iInter
  intro u
  split
  · exact measurableSet_interior_mem u
  · exact (measurableSet_interior_mem u).compl

private def firstLineEvent {ι : Type*} (roots : ι → Address) : Set ReproductionField :=
  {ω | ∀ j, roots j ∈ criticalStoppedLine 0 ω}

private theorem measurableSet_firstLineEvent {ι : Type*} (roots : ι → Address)
    (hroots : Function.Injective roots) : MeasurableSet (firstLineEvent roots) := by
  let : Countable ι := hroots.countable
  change MeasurableSet {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
  simp only [Set.ofPred_forall]
  exact .iInter fun j => (measurableSet_mem (roots j)).preimage measurable_stoppedLine_zero

private theorem observation_eq_fill {I : Finset Address} {ω : ReproductionField}
    (hω : ω ∈ interiorCell I) :
    firstLineObservation ω =
      (criticalStoppedLine 0 (fillInterior I (readInterior I ω)),
        fillInterior I (readInterior I ω)) := by
  classical
  have hmask : (fun u =>
      if u ∈ firstLineInterior ω then ω u else (0, fun _ => 0)) =
      fillInterior I (readInterior I ω) := by
    funext u
    have hu : u ∈ firstLineInterior ω ↔ u ∈ I := Set.ext_iff.mp hω u
    by_cases h : u ∈ I <;> simp [fillInterior, readInterior, hu, h]
  refine Prod.ext ?_ hmask
  change criticalStoppedLine 0 ω = criticalStoppedLine 0 (fillInterior I (readInterior I ω))
  rw [← hmask]
  refine (stoppedLine_zero_mask ω).symm.trans (congrArg (criticalStoppedLine 0) ?_)
  funext u
  by_cases h : u ∈ firstLineInterior ω
  · rw [ite_eq_left h]
    exact ite_eq_left (show _ from h)
  · rw [ite_eq_right h]
    exact ite_eq_right (show ¬ _ from h)

private theorem interiorEvent_preimage {ι : Type*} (roots : ι → Address) (I : Finset Address) :
    interiorCell I ∩ firstLineEvent roots =
      readInterior I ⁻¹' (fillInterior I ⁻¹' (interiorCell I ∩ firstLineEvent roots)) := by
  classical
  have hr (ω : ReproductionField) :
      readInterior I (fillInterior I (readInterior I ω)) = readInterior I ω := by
    funext u
    exact dite_eq_left (show u.val ∈ I from u.property)
  ext ω
  constructor
  · rintro ⟨hI, hE⟩
    refine ⟨interiorCell_congr (hr ω).symm hI, fun j => ?_⟩
    have hline : criticalStoppedLine 0 ω =
        criticalStoppedLine 0 (fillInterior I (readInterior I ω)) :=
      congrArg Prod.fst (observation_eq_fill hI)
    rw [← hline]
    exact hE j
  · rintro ⟨hI, hE⟩
    have hcell := interiorCell_congr (hr ω) hI
    refine ⟨hcell, fun j => ?_⟩
    have hline : criticalStoppedLine 0 ω =
        criticalStoppedLine 0 (fillInterior I (readInterior I ω)) :=
      congrArg Prod.fst (observation_eq_fill hcell)
    rw [hline]
    exact hE j

private theorem line_past_interior {ω : ReproductionField} {u : Address}
    (hu : u ∈ criticalStoppedLine 0 ω) {k : ℕ} (hk : k < u.length) :
    u.take k ∈ firstLineInterior ω := by
  refine ⟨present_take hu.1 k, fun j hj => ?_⟩
  rw [List.length_take_of_le hk.le] at hj
  rw [List.take_take, Nat.min_eq_left hj]
  simpa only [neg_zero] using hu.2.1 j (hj.trans_lt hk)

/-- On its endpoints, the observed mask retains the original positions. -/
theorem firstLineObservation_position (ω : ReproductionField) {u : Address}
    (hu : u ∈ criticalStoppedLine 0 ω) :
    position 0 (firstLineObservation ω).2 u = position 0 ω u := by
  classical
  apply (strictAncestor_congr u ?_).2
  intro k hk
  exact ite_eq_left (line_past_interior hu hk)

/-- The masked field has the same first line as the original field. -/
theorem firstLineObservation_line (ω : ReproductionField) :
    criticalStoppedLine 0 (firstLineObservation ω).2 = criticalStoppedLine 0 ω := by
  classical
  refine (congrArg (criticalStoppedLine 0) ?_).trans (stoppedLine_zero_mask ω)
  funext u
  by_cases h : u ∈ firstLineInterior ω
  · change (if u ∈ firstLineInterior ω then ω u else (0, fun _ => 0)) = _
    rw [ite_eq_left h]
    exact (ite_eq_left (show _ from h)).symm
  · change (if u ∈ firstLineInterior ω then ω u else (0, fun _ => 0)) = _
    rw [ite_eq_right h]
    exact (ite_eq_right (show ¬ _ from h)).symm

private theorem line_not_interior {ω : ReproductionField} {u : Address}
    (hu : u ∈ criticalStoppedLine 0 ω) : u ∉ firstLineInterior ω := by
  intro h
  have hp := h.2 u.length le_rfl
  rw [List.take_length] at hp
  exact (not_lt_of_ge hp) (by simpa only [neg_zero] using hu.2.2)

private theorem line_prefix_eq {ω : ReproductionField} {u v w : Address}
    (hu : u ∈ criticalStoppedLine 0 ω) (hv : v ∈ criticalStoppedLine 0 ω)
    (huw : u <+: w) (hvw : v <+: w) : u = v := by
  have he (a b : Address) (ha : a <+: w) (hb : b <+: w) (hlen : a.length ≤ b.length) :
      b.take a.length = a := by
    rw [List.prefix_iff_eq_take.mp hb, List.take_take, Nat.min_eq_left hlen]
    exact (List.prefix_iff_eq_take.mp ha).symm
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact (line_not_interior hu (he u v huw hvw h.le ▸ line_past_interior hv h)).elim
  · simpa only [h, List.take_length] using (he u v huw hvw h.le).symm
  · exact (line_not_interior hv (he v u hvw huw h.le ▸ line_past_interior hu h)).elim

private theorem endpoint_append_injective {ι : Type*} {roots : ι → Address}
    (hroots : Function.Injective roots) {ω : ReproductionField}
    (hE : ω ∈ firstLineEvent roots) :
    Function.Injective fun p : ι × Address => roots p.1 ++ p.2 := by
  rintro ⟨j, v⟩ ⟨j', v'⟩ h
  change roots j ++ v = roots j' ++ v' at h
  have hj := hroots (line_prefix_eq (hE j) (hE j') ⟨v, rfl⟩ ⟨v', h.symm⟩)
  subst j'
  exact Prod.ext rfl (List.append_cancel_left h)

private theorem interior_disjoint_endpoints {ι : Type*} (roots : ι → Address)
    {I : Finset Address} {ω : ReproductionField} (hI : ω ∈ interiorCell I)
    (hE : ω ∈ firstLineEvent roots) :
    Disjoint (I : Set Address) (Set.range fun p : ι × Address => roots p.1 ++ p.2) := by
  rw [Set.disjoint_left]
  rintro u hu ⟨⟨j, v⟩, hv⟩
  have hpre : roots j <+: u := ⟨v, hv⟩
  have hint : u ∈ firstLineInterior ω := (Set.ext_iff.mp hI u).mpr hu
  exact line_not_interior (hE j)
    ((List.prefix_iff_eq_take.mp hpre).symm ▸ interior_take hint (roots j).length)

private theorem firstLineJointLaw_cell {ι : Type*} (roots : ι → Address)
    (hroots : Function.Injective roots) (I : Finset Address) :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let E := interiorCell I ∩ firstLineEvent roots
    (P.restrict E).map (fun ω => (firstLineObservation ω, firstLineFreshFields roots ω)) =
      ((P.restrict E).map firstLineObservation).prod (Measure.infinitePi fun _ : ι => P) := by
  classical
  intro P E
  by_cases h : E.Nonempty
  · obtain ⟨ω, hI, hE⟩ := h
    let J := Measure.infinitePi (fun _ : (I : Set Address) => sharedShiftCriticalBinaryLaw)
    let Q := Measure.infinitePi (fun _ : ι => P)
    let F (η : ReproductionField) := (readInterior I η, fun j =>
      criticalDescendantField η (roots j))
    let G (x : ↥(I : Set Address) → Reproduction) :=
      (criticalStoppedLine 0 (fillInterior I x), fillInterior I x)
    let B := fillInterior I ⁻¹' E
    have hB : MeasurableSet B := measurable_fillInterior I
      ((measurableSet_interiorCell I).inter (measurableSet_firstLineEvent roots hroots))
    have hF : Measurable F := (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
      (Measurable.of_eval fun j => Measurable.of_eval fun v => by
        simpa only [criticalDescendantField_apply] using measurable_pi_apply (roots j ++ v))
    have hG : Measurable G :=
      (measurable_stoppedLine_zero.comp (measurable_fillInterior I)).prodMk
        (measurable_fillInterior I)
    have hpre : E = F ⁻¹' (B ×ˢ (Set.univ : Set (ι → ReproductionField))) := by
      rw [show F ⁻¹' (B ×ˢ Set.univ) = readInterior I ⁻¹' B by
        ext η
        simp [F]]
      exact interiorEvent_preimage roots I
    have hlaw : P.map F = J.prod Q :=
      CriticalBinaryStoppedLine.interior_rootFields_law sharedShiftCriticalBinaryLaw I roots
        (endpoint_append_injective hroots hE) (interior_disjoint_endpoints roots hI hE)
    have hr : (P.restrict E).map F = (J.restrict B).prod Q := by
      rw [hpre, ← Measure.restrict_map hF (hB.prod MeasurableSet.univ), hlaw,
        Measure.restrict_prod_eq_prod_univ]
    have heq : (fun η => (firstLineObservation η, firstLineFreshFields roots η))
        =ᵐ[P.restrict E] Prod.map G id ∘ F := by
      filter_upwards [self_mem_ae_restrict ((measurableSet_interiorCell I).inter
        (measurableSet_firstLineEvent roots hroots))] with η hη
      exact Prod.ext (observation_eq_fill hη.1) (funext fun j => ite_eq_left (hη.2 j))
    have hobs : (P.restrict E).map firstLineObservation = (J.restrict B).map G := by
      calc
        _ = (P.restrict E).map (G ∘ Prod.fst ∘ F) :=
          Measure.map_congr (heq.mono fun _ he => congrArg Prod.fst he)
        _ = _ := by
          rw [← Measure.map_map hG (measurable_fst.comp hF), ← Measure.map_map measurable_fst hF,
            hr, Measure.map_fst_prod, measure_univ, one_smul]
    rw [Measure.map_congr heq, ← Measure.map_map (hG.prodMap measurable_id) hF, hr,
      ← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id, hobs]
  · simp [Set.not_nonempty_iff_eq_empty.mp h]

private theorem firstLineInterior_finite {ω : ReproductionField}
    (hf : totalSurvivingProgeny 0 ω ≠ ⊤) : (firstLineInterior ω).Finite := by
  classical
  have hmem (u : Address) :
      u ∈ firstLineInterior ω ↔ Present (tree ω) u ∧ SurvivesAt 0 ω u :=
    and_congr_right fun _ => ⟨fun h k => h k.val (Nat.le_of_lt_succ k.isLt),
      fun h k hk => h ⟨k, Nat.lt_succ_of_le hk⟩⟩
  let f (u : Address) : ℝ≥0∞ := if u ∈ firstLineInterior ω then 1 else 0
  have hsum : (∑' u, f u) = totalSurvivingProgeny 0 ω := by
    rw [← ENNReal.tsum_fiberwise f List.length]
    unfold totalSurvivingProgeny
    apply tsum_congr
    intro n
    rw [tsum_subtype, tsum_eq_sum (s := survivingGeneration 0 ω n)]
    · have he (u : Address) (hu : u ∈ survivingGeneration 0 ω n) :
          u ∈ List.length ⁻¹' {n} ∧ u ∈ firstLineInterior ω := by
        obtain ⟨hg, hs⟩ := (mem_survivingGeneration _ _ _ _).mp hu
        obtain ⟨hp, hl⟩ := (mem_generation _ _ _).mp hg
        exact ⟨hl, (hmem u).mpr ⟨hp, hs⟩⟩
      calc
        _ = ∑ _u ∈ survivingGeneration 0 ω n, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Set.indicator_of_mem (he u hu).1]
          exact ite_eq_left (he u hu).2
        _ = _ := by simp
    · intro u hu
      by_cases hl : u ∈ List.length ⁻¹' {n}
      · rw [Set.indicator_of_mem hl]
        exact ite_eq_right (fun hi => hu ((mem_survivingGeneration _ _ _ _).mpr
          ⟨(mem_generation _ _ _).mpr ⟨((hmem u).mp hi).1, hl⟩, ((hmem u).mp hi).2⟩))
      · exact Set.indicator_of_notMem hl _
  exact (ENNReal.finite_const_le_of_tsum_ne_top (hsum ▸ hf) one_ne_zero).subset
    (fun u hu => by simp [f, hu])

/-- Independence of the stopped reproduction fields from the finite exploration.
The joint law on each fixed-interior event factors before summing over interiors. -/
theorem firstLine_freshCopies {ι : Type*} (roots : ι → Address)
    (hroots : Function.Injective roots) :
    let P := fieldLaw sharedShiftCriticalBinaryLaw
    let E := {ω : ReproductionField | ∀ j, roots j ∈ criticalStoppedLine 0 ω}
    IndepFun firstLineObservation (firstLineFreshFields roots) (ProbabilityTheory.cond P E) ∧
      (P.restrict E).map (firstLineFreshFields roots) =
        (P E) • Measure.infinitePi (fun _ : ι => P) ∧
      (P.restrict E).map (fun ω => (firstLineObservation ω, firstLineFreshFields roots ω)) =
        ((P.restrict E).map firstLineObservation).prod (Measure.infinitePi fun _ : ι => P) := by
  classical
  intro P E
  let C (I : Finset Address) := interiorCell I ∩ E
  let Q := Measure.infinitePi (fun _ : ι => P)
  have hE : MeasurableSet E := measurableSet_firstLineEvent roots hroots
  have hC (I : Finset Address) : MeasurableSet (C I) := (measurableSet_interiorCell I).inter hE
  have hdis : Pairwise (Disjoint on C) := by
    intro I J hne
    apply Set.disjoint_left.mpr
    intro ω hI hJ
    exact hne (Finset.coe_injective ((show firstLineInterior ω = ↑I from hI.1).symm.trans hJ.1))
  have hcover : (⋃ I, C I) =ᵐ[P] E := by
    filter_upwards [ae_totalSurvivingProgeny_ne_top 0] with ω hω
    have hf := firstLineInterior_finite hω
    apply propext
    simp only [Set.mem_iUnion, C, Set.mem_inter_iff, interiorCell, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hf.toFinset, hf.coe_toFinset.symm, h⟩⟩
  have hsplit : P.restrict E = Measure.sum fun I => P.restrict (C I) :=
    (Measure.restrict_congr_set hcover.symm).trans (Measure.restrict_iUnion hdis hC)
  have hm := measurable_firstLineFreshFields roots
  have ho := measurable_firstLineObservation
  have hp := ho.prodMk hm
  have hjoint : (P.restrict E).map (fun ω => (firstLineObservation ω,
      firstLineFreshFields roots ω)) = ((P.restrict E).map firstLineObservation).prod Q := by
    rw [hsplit, Measure.map_sum hp.aemeasurable, Measure.map_sum ho.aemeasurable,
      Measure.prod_sum_left]
    exact congrArg Measure.sum (funext fun I => firstLineJointLaw_cell roots hroots I)
  have hmarg : (P.restrict E).map (firstLineFreshFields roots) = P E • Q := by
    change (P.restrict E).map (Prod.snd ∘ (fun ω =>
      (firstLineObservation ω, firstLineFreshFields roots ω))) = _
    rw [← Measure.map_map measurable_snd hp, hjoint, Measure.map_snd_prod,
      Measure.map_apply ho MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map ho.aemeasurable hm.aemeasurable).2 ?_,
    hmarg, hjoint⟩
  rw [ProbabilityTheory.cond, Measure.map_smul _ hp.aemeasurable,
    Measure.map_smul _ ho.aemeasurable, Measure.map_smul _ hm.aemeasurable, hjoint, hmarg]
  by_cases hzero : P E = 0
  · rw [Measure.restrict_eq_zero.mpr hzero]
    simp
  · rw [← Measure.prod_smul_left, smul_smul,
      ENNReal.inv_mul_cancel hzero (measure_ne_top _ _), one_smul]

end BGW.BranchingRandomWalk.AddressedNermanRatio.BranchingProcess
