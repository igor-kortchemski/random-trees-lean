/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.CriticalBinaryStoppedLineAuxCut
import all BGW.BranchingRandomWalk.FiniteExplorationFactorizationAux

/-!
# Finite exploration of the first lower line

An interior cell and its observation depend only on the coordinates in its interior.
The distinct boundary addresses give disjoint fresh reproduction fields; their product law with
the interior coordinates is the shared factorization of `FiniteExplorationFactorizationAux`.
-/

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped Classical ENNReal

namespace BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

open BGW.LocallyFinite

private def interiorCell (t : ℝ) (I : Finset Address) : Set ReproductionField :=
  {ω | {u | lowerInterior t ω u} = (I : Set Address)}

private def readInterior (I : Finset Address) (ω : ReproductionField) :
    ↥(I : Set Address) → Reproduction := fun u => ω u

private def fillInterior (I : Finset Address) (ξ : ↥(I : Set Address) → Reproduction) :
    ReproductionField := fun u => if h : u ∈ I then ξ ⟨u, h⟩ else (0, fun _ => 0)

private theorem measurable_readInterior (I : Finset Address) : Measurable (readInterior I) :=
  Measurable.of_eval fun u => measurable_pi_apply u.val

private theorem measurable_fillInterior (I : Finset Address) : Measurable (fillInterior I) := by
  apply Measurable.of_eval
  intro u
  by_cases h : u ∈ I
  · simpa only [fillInterior, dite_eq_left h] using
      measurable_pi_apply (⟨u, h⟩ : (I : Set Address))
  · simp only [fillInterior, dite_eq_right h]
    exact measurable_const

private theorem interiorCell_congr {t : ℝ} {I : Finset Address} {ω η : ReproductionField}
    (h : readInterior I ω = readInterior I η) (hω : ω ∈ interiorCell t I) :
    η ∈ interiorCell t I := by
  have hi (u : Address) : lowerInterior t ω u ↔ u ∈ I :=
    Set.ext_iff.mp hω u
  have ha (u : Address) : lowerInterior t ω u ↔ lowerInterior t η u := by
    induction u using WellFounded.induction (measure List.length).wf with
    | h u ih =>
      constructor
      · intro hu
        apply (interior_congr u ?_).mp hu
        intro k _
        exact congrFun h ⟨u.take k, (hi _).mp (lowerInterior_take hu k)⟩
      · intro hu
        apply (interior_congr u ?_).mpr hu
        intro k hk
        have hl : (u.take k).length < u.length := by rw [List.length_take_of_le hk.le]; exact hk
        have hp := (ih (u.take k) hl).mpr (lowerInterior_take hu k)
        exact congrFun h ⟨u.take k, (hi _).mp hp⟩
  exact Set.ext fun u => (ha u).symm.trans (hi u)

private theorem readInterior_fillInterior (I : Finset Address)
    (ξ : ↥(I : Set Address) → Reproduction) : readInterior I (fillInterior I ξ) = ξ := by
  funext u
  have hu : u.val ∈ I := u.property
  simp only [readInterior, fillInterior, dite_eq_left hu]

private theorem measurableSet_lowerInterior (t : ℝ) (u : Address) :
    MeasurableSet {ω | lowerInterior t ω u} :=
  ((measurableSet_present u).preimage measurable_tree).inter (measurableSet_survivesAt t u)

private theorem measurableSet_interiorCell (t : ℝ) (I : Finset Address) :
    MeasurableSet (interiorCell t I) := by
  rw [show interiorCell t I = ⋂ u : Address,
    if u ∈ I then {ω | lowerInterior t ω u} else {ω | lowerInterior t ω u}ᶜ by
      ext ω
      simp only [interiorCell, Set.mem_ofPred_eq, Set.ext_iff, Finset.mem_coe, Set.mem_iInter]
      apply forall_congr'
      intro u
      by_cases h : u ∈ I <;> simp [h]]
  apply MeasurableSet.iInter
  intro u
  split
  · exact measurableSet_lowerInterior t u
  · exact (measurableSet_lowerInterior t u).compl

private theorem observe_eq_fillInterior {t : ℝ} {I : Finset Address} {ω : ReproductionField}
    (hω : ω ∈ interiorCell t I) : observe t ω = fillInterior I (readInterior I ω) := by
  funext u
  have hu : lowerInterior t ω u ↔ u ∈ I := Set.ext_iff.mp hω u
  by_cases hi : u ∈ I
  · simp only [observe, ite_eq_left (hu.mpr hi), fillInterior, dite_eq_left hi, readInterior]
  · simp only [observe, ite_eq_right (mt hu.mp hi), fillInterior, dite_eq_right hi]

private theorem interiorCell_inter_preimage (t : ℝ) (I : Finset Address)
    (A : Set ReproductionField) :
    interiorCell t I ∩ observe t ⁻¹' A =
      readInterior I ⁻¹' (fillInterior I ⁻¹' (interiorCell t I ∩ A)) := by
  ext ω
  have h := readInterior_fillInterior I (readInterior I ω)
  constructor
  · rintro ⟨hω, hA⟩
    refine ⟨interiorCell_congr h.symm hω, ?_⟩
    change observe t ω ∈ A at hA
    simpa only [← observe_eq_fillInterior hω] using hA
  · rintro ⟨hω, hA⟩
    have hcell := interiorCell_congr h hω
    refine ⟨hcell, ?_⟩
    change observe t ω ∈ A
    rw [observe_eq_fillInterior hcell]
    exact hA

private def boundary (I : Finset Address) : Set Address :=
  {u | u ∉ I ∧ ∀ k < u.length, u.take k ∈ I}

private theorem lowerLine_iff_boundary {t : ℝ} {I : Finset Address} {ω : ReproductionField}
    {u : Address} (hω : ω ∈ interiorCell t I) :
    u ∈ lowerLine t ω ↔ u ∈ boundary I ∧ Present (tree ω) u := by
  have hi (v : Address) : lowerInterior t ω v ↔ v ∈ I := Set.ext_iff.mp hω v
  change (Present (tree ω) u ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _
  constructor
  · rintro ⟨hp, hpast, hnow⟩
    refine ⟨⟨?_, fun k hk => (hi _).mp ?_⟩, hp⟩
    · intro hu
      have hkeep := ((lowerInterior_iff t ω u).mp ((hi u).mpr hu)).2 u.length le_rfl
      rw [List.take_length] at hkeep
      exact (not_lt_of_ge hkeep) hnow
    · rw [lowerInterior_iff]
      refine ⟨present_take hp k, fun j hj => ?_⟩
      rw [List.length_take_of_le hk.le] at hj
      rw [List.take_take, Nat.min_eq_left hj]
      exact hpast j (hj.trans_lt hk)
  · rintro ⟨⟨hnot, hI⟩, hp⟩
    have hpast (k : ℕ) (hk : k < u.length) : -t ≤ position 0 ω (u.take k) := by
      have hs := ((lowerInterior_iff t ω _).mp ((hi _).mpr (hI k hk))).2
        (u.take k).length le_rfl
      simpa only [List.take_length] using hs
    refine ⟨hp, hpast, lt_of_not_ge fun hpos => hnot ((hi u).mp ?_)⟩
    rw [lowerInterior_iff]
    refine ⟨hp, fun k hk => ?_⟩
    rcases hk.lt_or_eq with hlt | rfl
    · exact hpast k hlt
    · simpa only [List.take_length] using hpos

private theorem boundary_prefix_eq {I : Finset Address} {u v w : Address}
    (hu : u ∈ boundary I) (hv : v ∈ boundary I) (huw : u <+: w) (hvw : v <+: w) :
    u = v := by
  have he (a b : Address) (ha : a <+: w) (hb : b <+: w) (hlen : a.length ≤ b.length) :
      b.take a.length = a := by
    rw [List.prefix_iff_eq_take.mp hb, List.take_take, Nat.min_eq_left hlen]
    exact (List.prefix_iff_eq_take.mp ha).symm
  rcases lt_trichotomy u.length v.length with h | h | h
  · exact (hu.1 ((he u v huw hvw h.le) ▸ hv.2 u.length h)).elim
  · simpa only [h, List.take_length] using (he u v huw hvw h.le).symm
  · exact (hv.1 ((he v u hvw huw h.le) ▸ hu.2 v.length h)).elim

private theorem exists_boundary_prefix {I : Finset Address} {w : Address} (hw : w ∉ I) :
    ∃ u : boundary I, u.val <+: w := by
  let B : Set ℕ := {k | k ≤ w.length ∧ w.take k ∉ I}
  have hB : B.Nonempty := ⟨w.length, le_rfl, by simpa only [List.take_length] using hw⟩
  let k := sInf B
  obtain ⟨hlen, hx⟩ : k ∈ B := Nat.sInf_mem hB
  refine ⟨⟨w.take k, hx, fun j hj => ?_⟩, List.take_prefix _ _⟩
  rw [List.length_take_of_le hlen] at hj
  rw [List.take_take, Nat.min_eq_left hj.le]
  exact not_not.mp (fun hn => Nat.notMem_of_lt_sInf hj
    (show j ∈ B from ⟨hj.le.trans hlen, hn⟩))

private theorem boundary_length_le (I : Finset Address) (u : boundary I) :
    u.val.length ≤ I.sup List.length + 1 := by
  by_contra! h
  have hi := u.property.2 (I.sup List.length + 1) h
  have hb := Finset.le_sup (f := List.length) hi
  rw [List.length_take_of_le h.le] at hb
  omega

private theorem interior_not_prefix {I : Finset Address} {u v : Address}
    (hu : u ∈ boundary I) (hv : v ∈ I) (hI : ∀ w ∈ I, ∀ k, w.take k ∈ I) :
    ¬ u <+: v := fun h => hu.1 ((List.prefix_iff_eq_take.mp h).symm ▸ hI v hv u.length)

private theorem interior_prefix_closed {t : ℝ} {I : Finset Address} {ω : ReproductionField}
    (hω : ω ∈ interiorCell t I) : ∀ u ∈ I, ∀ k, u.take k ∈ I := by
  intro u hu k
  exact (Set.ext_iff.mp hω (u.take k)).mp
    (lowerInterior_take ((Set.ext_iff.mp hω u).mpr hu) k)

private theorem boundary_append_injective (I : Finset Address) :
    Injective (fun p : boundary I × Address => p.1.val ++ p.2) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  change u.val ++ v = u'.val ++ v' at h
  have hu := boundary_prefix_eq u.property u'.property (w := u.val ++ v)
    ⟨v, rfl⟩ ⟨v', h.symm⟩
  have hh : u = u' := Subtype.ext hu
  subst u'
  exact Prod.ext rfl (List.append_cancel_left h)

private theorem interior_subtree_law (L : Measure Reproduction) [IsProbabilityMeasure L]
    (I : Finset Address) (u : boundary I)
    (hI : ∀ w ∈ I, ∀ k, w.take k ∈ I) :
    (fieldLaw L).map (fun ω => (readInterior I ω, criticalDescendantField ω u.val)) =
      (Measure.infinitePi fun _ : (I : Set Address) => L).prod (fieldLaw L) := by
  let G (ω : ReproductionField) :=
    (readInterior I ω, fun v : boundary I => criticalDescendantField ω v.val)
  let f (g : ↥(boundary I) → ReproductionField) := g u
  have hf : Measurable f := measurable_pi_apply _
  have hG : Measurable G := (measurable_readInterior I).prodMk (Measurable.of_eval fun v => by
    apply Measurable.of_eval
    intro w
    simpa only [criticalDescendantField_apply] using measurable_pi_apply (v.val ++ w))
  have hd : Disjoint (I : Set Address)
      (Set.range fun p : boundary I × Address => p.1.val ++ p.2) := by
    rw [Set.disjoint_left]
    rintro w hw ⟨⟨b, x⟩, hx⟩
    exact interior_not_prefix b.property hw hI ⟨x, hx⟩
  have hlaw : (fieldLaw L).map G =
      (Measure.infinitePi fun _ : (I : Set Address) => L).prod
        (Measure.infinitePi fun _ : boundary I => fieldLaw L) :=
    interior_rootFields_law L I Subtype.val (boundary_append_injective I) hd
  change (fieldLaw L).map (Prod.map id f ∘ G) = _
  rw [← Measure.map_map (measurable_id.prodMap hf) hG, hlaw,
    ← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id, Measure.infinitePi_map_eval]

end BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
