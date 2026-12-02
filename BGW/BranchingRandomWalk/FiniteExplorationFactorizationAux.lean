/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.BranchingRandomWalk.CriticalBinarySpinalChange
import Mathlib.Probability.Independence.InfinitePi

/-!
# Finite-exploration factorization of the reproduction field

Under the iid field law, the coordinates in a fixed finite interior and the whole descendant
fields at indexed roots are independent. The interior coordinates are iid, and each descendant
field is a fresh copy of the field, provided the addresses `roots j ++ v` are distinct and none
of them lies in the interior.
-/

open Function MeasureTheory ProbabilityTheory

namespace BGW.BranchingRandomWalk.CriticalBinaryStoppedLine

open BGW.LocallyFinite

/-- Along two injective families of addresses with disjoint ranges, the field coordinates are
two independent iid families. -/
private theorem disjoint_coordinate_law {α β : Type*} (L : Measure Reproduction)
    [IsProbabilityMeasure L] (e : α → Address) (f : β → Address)
    (he : Injective e) (hf : Injective f) (hd : Disjoint (Set.range e) (Set.range f)) :
    (fieldLaw L).map (fun ω => ((fun i => ω (e i)), fun j => ω (f j))) =
      (Measure.infinitePi fun _ : α => L).prod (Measure.infinitePi fun _ : β => L) := by
  have hi : iIndepFun (fun (u : Address) (ω : ReproductionField) => ω u) (fieldLaw L) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  let le : ((i : Set.range e) → Reproduction) → α → Reproduction :=
    fun x i => x ⟨e i, Set.mem_range_self i⟩
  let lf : ((j : Set.range f) → Reproduction) → β → Reproduction :=
    fun x j => x ⟨f j, Set.mem_range_self j⟩
  have hl : Measurable le := Measurable.of_eval fun _ => measurable_pi_apply _
  have hr : Measurable lf := Measurable.of_eval fun _ => measurable_pi_apply _
  have hp : IndepFun (fun (ω : ReproductionField) i => ω (e i))
      (fun ω j => ω (f j)) (fieldLaw L) :=
    (hi.indepFun_set _ _ hd (fun _ => measurable_pi_apply _)).comp hl hr
  have hme : Measurable (fun (ω : ReproductionField) i => ω (e i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have hmf : Measurable (fun (ω : ReproductionField) i => ω (f i)) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  rw [hp.map_prod_eq_prod_map_map hme.aemeasurable hmf.aemeasurable]
  exact congrArg₂ Measure.prod (Measure.map_infinitePi_infinitePi_of_inj he)
    (Measure.map_infinitePi_infinitePi_of_inj hf)

/-- The coordinates in a finite interior `I` and the whole descendant fields at the roots are
independent, with iid interior coordinates and fresh descendant fields, when the addresses
`roots j ++ v` are distinct and avoid `I`. The proof curries the root-indexed coordinates. -/
private theorem interior_rootFields_law {ι : Type*} (L : Measure Reproduction)
    [IsProbabilityMeasure L] (I : Finset Address) (roots : ι → Address)
    (hinj : Injective fun p : ι × Address => roots p.1 ++ p.2)
    (hd : Disjoint (I : Set Address) (Set.range fun p : ι × Address => roots p.1 ++ p.2)) :
    (fieldLaw L).map (fun ω => ((fun u : ↥(I : Set Address) => ω u),
      fun j => criticalDescendantField ω (roots j))) =
      (Measure.infinitePi fun _ : (I : Set Address) => L).prod
        (Measure.infinitePi fun _ : ι => fieldLaw L) := by
  let e (p : ι × Address) := roots p.1 ++ p.2
  let F (ω : ReproductionField) := ((fun u : ↥(I : Set Address) => ω u), fun p => ω (e p))
  let c := MeasurableEquiv.curry ι Address Reproduction
  have hd' : Disjoint (Set.range (Subtype.val : ↥(I : Set Address) → Address))
      (Set.range e) := by
    rwa [Subtype.range_coe]
  have hF : Measurable F := (Measurable.of_eval fun _ => measurable_pi_apply _).prodMk
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hcomp : (fun ω => ((fun u : ↥(I : Set Address) => ω u),
      fun j => criticalDescendantField ω (roots j))) = Prod.map id c ∘ F := by
    funext ω
    exact Prod.ext rfl (funext fun j => funext fun v => criticalDescendantField_apply ω _ v)
  rw [hcomp, ← Measure.map_map (measurable_id.prodMap c.measurable) hF,
    show (fieldLaw L).map F = _ from
      disjoint_coordinate_law L _ e Subtype.val_injective hinj hd',
    ← Measure.map_prod_map _ _ measurable_id c.measurable, Measure.map_id]
  exact congrArg ((Measure.infinitePi fun _ : (I : Set Address) => L).prod)
    (Measure.infinitePi_map_curry fun (_ : ι) (_ : Address) => L)

end BGW.BranchingRandomWalk.CriticalBinaryStoppedLine
