/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.BranchingRandomWalk.ChaseEscapeCTMCAux
import BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxLaw

/-!
# Private finite-set clock blocks for chase--escape

These helpers package independent scalar clocks into boundary infection clocks and shifted
reproduction fields.
-/

@[expose] public section
noncomputable section

namespace BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteSet

open MeasureTheory ProbabilityTheory Set Function
open BGW.LocallyFinite
open scoped Classical ENNReal NNReal BigOperators

private abbrev BranchIndex := Unit ⊕ ((_ : Address) × (Unit ⊕ ℕ))

private def branchCoordinate (b : Address) (j : BranchIndex) : Address × Fin 2 :=
  match j with
  | Sum.inl _ => (b, 1)
  | Sum.inr ⟨v, Sum.inl _⟩ => (b ++ v, 0)
  | Sum.inr ⟨v, Sum.inr k⟩ => (b ++ v ++ [k + 1], 1)

private theorem branchCoordinate_injective {B : Type*} (root : B → Address)
    (hroot : ∀ b b' (v v' : Address), root b ++ v = root b' ++ v' → b = b') :
    Function.Injective fun q : (_ : B) × BranchIndex => branchCoordinate (root q.1) q.2 := by
  rintro ⟨b, j⟩ ⟨b', j'⟩ heq
  have haddr := congrArg Prod.fst heq
  cases j with
  | inl u =>
    cases u
    cases j' with
    | inl u' =>
      cases u'
      have hb : b = b' := by
        apply hroot b b' [] []
        simpa [branchCoordinate] using haddr
      subst b'
      rfl
    | inr p =>
      rcases p with ⟨v', j'⟩
      cases j' with
      | inl u' => simp [branchCoordinate] at heq
      | inr k' =>
        have hb := hroot b b' [] (v' ++ [k' + 1]) (by
          simpa [branchCoordinate, List.append_assoc] using haddr)
        subst b'
        simp [branchCoordinate] at haddr
  | inr p =>
    rcases p with ⟨v, j⟩
    cases j with
    | inl u =>
      cases u
      cases j' with
      | inl u' => simp [branchCoordinate] at heq
      | inr p' =>
        rcases p' with ⟨v', j'⟩
        cases j' with
        | inl u' =>
          cases u'
          have hb := hroot b b' v v' (by simpa [branchCoordinate] using haddr)
          subst b'
          have hv : v = v' := by
            apply List.append_right_injective (root b)
            simpa [branchCoordinate] using haddr
          subst v'
          rfl
        | inr k' => simp [branchCoordinate] at heq
    | inr k =>
      cases j' with
      | inl u' =>
        cases u'
        have hb := hroot b b' (v ++ [k + 1]) [] (by
          simpa [branchCoordinate, List.append_assoc] using haddr)
        subst b'
        simp [branchCoordinate] at haddr
      | inr p' =>
        rcases p' with ⟨v', j'⟩
        cases j' with
        | inl u' => simp [branchCoordinate] at heq
        | inr k' =>
          have hb := hroot b b' (v ++ [k + 1]) (v' ++ [k' + 1]) (by
            simpa [branchCoordinate, List.append_assoc] using haddr)
          subst b'
          have hvv : v ++ [k + 1] = v' ++ [k' + 1] := by
            apply List.append_right_injective (root b)
            simpa [branchCoordinate, List.append_assoc] using haddr
          have hv : v = v' := by
            have hd := congrArg List.dropLast hvv
            simpa using hd
          subst v'
          have hk : k = k' := by
            have hs := List.append_right_injective v hvv
            simp at hs
            omega
          subst k'
          rfl

private theorem infinitePi_sum_map_prod_family {ι κ : Type*} (μ : ι ⊕ κ → Measure ℝ)
    [∀ s, IsProbabilityMeasure (μ s)] :
    (Measure.infinitePi μ).map (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ κ => ℝ) =
      (Measure.infinitePi fun i : ι => μ (Sum.inl i)).prod
        (Measure.infinitePi fun j : κ => μ (Sum.inr j)) := by
  let N : Measure (ι ⊕ κ → ℝ) := Measure.infinitePi μ
  let L : (ι ⊕ κ → ℝ) → (ι → ℝ) := fun x i => x (Sum.inl i)
  let R : (ι ⊕ κ → ℝ) → (κ → ℝ) := fun x j => x (Sum.inr j)
  have hi : iIndepFun (fun (s : ι ⊕ κ) (x : ι ⊕ κ → ℝ) => x s) N :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hdis : Disjoint (Set.range (Sum.inl : ι → ι ⊕ κ))
      (Set.range (Sum.inr : κ → ι ⊕ κ)) := Set.isCompl_range_inl_range_inr.disjoint
  have hs := hi.indepFun_set _ _ hdis (fun _ => measurable_pi_apply _)
  let gL : ((i : Set.range (Sum.inl : ι → ι ⊕ κ)) → ℝ) → (ι → ℝ) :=
    fun x i => x ⟨Sum.inl i, Set.mem_range_self i⟩
  let gR : ((j : Set.range (Sum.inr : κ → ι ⊕ κ)) → ℝ) → (κ → ℝ) :=
    fun x j => x ⟨Sum.inr j, Set.mem_range_self j⟩
  have hgL : Measurable gL := Measurable.of_eval fun i => measurable_pi_apply _
  have hgR : Measurable gR := Measurable.of_eval fun j => measurable_pi_apply _
  have hLR : IndepFun L R N := hs.comp hgL hgR
  have hL : N.map L = Measure.infinitePi fun i : ι => μ (Sum.inl i) :=
    Measure.map_infinitePi_infinitePi_of_inj Sum.inl_injective
  have hR : N.map R = Measure.infinitePi fun j : κ => μ (Sum.inr j) :=
    Measure.map_infinitePi_infinitePi_of_inj Sum.inr_injective
  have H := hLR.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  rw [hL, hR] at H
  exact H

private theorem scalarReproductionLaw (η ξ : Measure ℝ)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun p : (_ : Address) × (Unit ⊕ ℕ) =>
        Sum.elim (fun _ => η) (fun _ => ξ) p.2).map
        (fun b v => (2, fun j => b ⟨v, Sum.inl ()⟩ - b ⟨v, Sum.inr j⟩)) =
      fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ) := by
  let _ : ∀ j : Unit ⊕ ℕ, IsProbabilityMeasure (Sum.elim (fun _ => η) (fun _ => ξ) j) :=
    fun j => by cases j <;> simp <;> infer_instance
  let P : Measure ((v : Address) → (Unit ⊕ ℕ) → ℝ) := Measure.infinitePi fun v =>
    Measure.infinitePi fun j : Unit ⊕ ℕ => Sum.elim (fun _ => η) (fun _ => ξ) j
  let H : (Unit ⊕ ℕ → ℝ) → Reproduction :=
    fun f => (2, fun j => f (Sum.inl ()) - f (Sum.inr j))
  have hcurry := Measure.infinitePi_map_piCurry
    (μ := fun v : Address => fun j : Unit ⊕ ℕ => Sum.elim (fun _ => η) (fun _ => ξ) j)
  calc
    _ = (P.map (fun b v => H (b v))) := by
      dsimp [P]
      rw [← hcurry, Measure.map_map (by fun_prop) (MeasurableEquiv.piCurry _).measurable]
      simp only [Function.comp_def, H, MeasurableEquiv.coe_piCurry, Sigma.curry]
    _ = Measure.infinitePi fun v : Address => sharedShiftLaw (Measure.dirac 2) η ξ := by
      dsimp [P]
      rw [Measure.infinitePi_map_pi
        (μ := fun v : Address => Measure.infinitePi fun j : Unit ⊕ ℕ =>
          Sum.elim (fun _ => η) (fun _ => ξ) j)
        (f := fun _ : Address => H) (fun v => by dsimp [H]; fun_prop)]
      congr 1
      funext v
      exact chaseEscapeClockBlock_sharedShiftLaw η ξ
    _ = fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ) := rfl

private theorem oneBranchLaw (η ξ : Measure ℝ) (b : Address)
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun j : BranchIndex =>
        (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b j).2).map
        (fun b => (b (Sum.inl ()), fun v =>
          (2, fun j => b (Sum.inr ⟨v, Sum.inl ()⟩) - b (Sum.inr ⟨v, Sum.inr j⟩)))) =
      ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ)) := by
  let _ : ∀ p : (_ : Address) × (Unit ⊕ ℕ),
      IsProbabilityMeasure (Sum.elim (fun _ => η) (fun _ => ξ) p.2) :=
    fun p => by cases p.2 <;> simp <;> infer_instance
  let μ : BranchIndex → Measure ℝ := fun j =>
    (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b j).2
  let Q := Measure.infinitePi fun p : (_ : Address) × (Unit ⊕ ℕ) =>
    Sum.elim (fun _ => η) (fun _ => ξ) p.2
  let G : (((_ : Address) × (Unit ⊕ ℕ)) → ℝ) → ReproductionField := fun b v =>
    (2, fun j => b ⟨v, Sum.inl ()⟩ - b ⟨v, Sum.inr j⟩)
  let _ : ∀ j : BranchIndex, IsProbabilityMeasure (μ j) := by
    intro j
    rcases j with _ | ⟨v, j⟩
    · simp [μ, branchCoordinate]
      infer_instance
    · cases j with
      | inl _ => simp [μ, branchCoordinate]; infer_instance
      | inr _ => simp [μ, branchCoordinate]; infer_instance
  let _ : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have hs := infinitePi_sum_map_prod_family μ
  have heval : (Measure.infinitePi fun _ : Unit => ξ).map (fun f => f ()) = ξ :=
    (measurePreserving_eval_infinitePi (fun _ : Unit => ξ) ()).map_eq
  change (Measure.infinitePi μ).map (fun b => (b (Sum.inl ()), fun v =>
    (2, fun j => b (Sum.inr ⟨v, Sum.inl ()⟩) - b (Sum.inr ⟨v, Sum.inr j⟩)))) = _
  dsimp only [μ] at hs
  have hright : (fun j : (_ : Address) × (Unit ⊕ ℕ) =>
      (![η, ξ] : Fin 2 → Measure ℝ) (branchCoordinate b (Sum.inr j)).2) =
      (fun p => Sum.elim (fun _ => η) (fun _ => ξ) p.2) := by
    funext p
    rcases p with ⟨v, j⟩
    cases j <;> rfl
  rw [hright] at hs
  calc
    _ = (((Measure.infinitePi μ).map
        (MeasurableEquiv.sumPiEquivProdPi fun _ : BranchIndex => ℝ)).map
          (Prod.map (fun f : Unit → ℝ => f ()) G)) := by
      exact (Measure.map_map (μ := Measure.infinitePi μ)
        (f := MeasurableEquiv.sumPiEquivProdPi fun _ : BranchIndex => ℝ)
        (g := Prod.map (fun f : Unit → ℝ => f ()) G) (by fun_prop)
          (MeasurableEquiv.sumPiEquivProdPi _).measurable).symm
    _ = (((Measure.infinitePi fun _ : Unit => ξ).prod Q).map
        (Prod.map (fun f : Unit → ℝ => f ()) G)) := by
      simpa [Q, μ, branchCoordinate, Sum.elim] using
        congrArg (fun m => m.map (Prod.map (fun f : Unit → ℝ => f ()) G)) hs
    _ = ((Measure.infinitePi fun _ : Unit => ξ).map (fun f => f ())).prod
        (Q.map G) := (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm
    _ = ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ)) := by
      rw [heval, scalarReproductionLaw η ξ]

private theorem branchLaw {B : Type*} [Fintype B] (root : B → Address)
    (hroot : ∀ b b' (v v' : Address), root b ++ v = root b' ++ v' → b = b')
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c b => ((c (root b)).2, fun v => chaseEscapeReproductionField c (root b ++ v))) =
      Measure.pi fun _ : B => ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ)) := by
  let coord : B → BranchIndex → Address × Fin 2 := fun b j => branchCoordinate (root b) j
  let H : ((b : B) → BranchIndex → ℝ) → (B → ℝ × ReproductionField) := fun x b =>
    (x b (Sum.inl ()), fun v =>
      (2, fun j => x b (Sum.inr ⟨v, Sum.inl ()⟩) - x b (Sum.inr ⟨v, Sum.inr j⟩)))
  let _ : ∀ j : Fin 2, IsProbabilityMeasure ((![η, ξ] : Fin 2 → Measure ℝ) j) :=
    fun j => by fin_cases j <;> simp <;> infer_instance
  have hinj : Function.Injective fun q : (b : B) × BranchIndex => coord q.1 q.2 := by
    simpa [coord] using branchCoordinate_injective root hroot
  have hblock := clockBlock_law coord hinj η ξ
  have hsrc : Measurable (fun c : Address → ℝ × ℝ =>
      (fun b j => clockScalar c (coord b j))) := by
    apply Measurable.of_eval
    intro b
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply (coord b j)).comp clockScalar_measurable
  calc
    _ = ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c b j => clockScalar c (coord b j))).map H := by
      rw [Measure.map_map (by fun_prop) hsrc]
      rfl
    _ = (Measure.infinitePi fun b : B => Measure.infinitePi fun j : BranchIndex =>
        (![η, ξ] : Fin 2 → Measure ℝ) (coord b j).2).map H := by rw [hblock]
    _ = Measure.infinitePi fun _ : B => ξ.prod
        (fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ)) := by
      dsimp [H]
      rw [Measure.infinitePi_map_pi
        (μ := fun b : B => Measure.infinitePi fun j : BranchIndex =>
          (![η, ξ] : Fin 2 → Measure ℝ) (coord b j).2)
        (f := fun b (x : BranchIndex → ℝ) =>
          (x (Sum.inl ()), fun v =>
            (2, fun j => x (Sum.inr ⟨v, Sum.inl ()⟩) - x (Sum.inr ⟨v, Sum.inr j⟩))))
        (fun b => by fun_prop)]
      congr 1
      funext b
      have hb := oneBranchLaw η ξ (root b)
      simpa [coord, H, Function.comp_def] using hb
    _ = _ := Measure.infinitePi_eq_pi
      (μ := fun _ : B => ξ.prod (fieldLaw (sharedShiftLaw (Measure.dirac 2) η ξ)))

private theorem map_pair_restrict {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ]
    (η ξ : Measure ℝ) [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    (S T : Set Address) (hST : Disjoint S T)
    (F : (S → ℝ × ℝ) → γ) (G : (T → ℝ × ℝ) → δ)
    (hF : Measurable F) (hG : Measurable G) :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => (F (fun i : S => c i.1), G (fun i : T => c i.1))) =
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => F (fun i : S => c i.1))).prod
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => G (fun i : T => c i.1))) := by
  let P : Measure (Address → ℝ × ℝ) := Measure.infinitePi fun _ : Address => η.prod ξ
  have hi : iIndepFun (fun (u : Address) (c : Address → ℝ × ℝ) => c u) P :=
    iIndepFun_infinitePi (X := fun _ c => c) (fun _ => measurable_id)
  have hs := hi.indepFun_set S T hST (fun _ => measurable_pi_apply _)
  have hcomp := hs.comp hF hG
  exact hcomp.map_prod_eq_prod_map_map
    (hF.comp (Measurable.of_eval fun i : S => measurable_pi_apply i.1)).aemeasurable
    (hG.comp (Measurable.of_eval fun i : T => measurable_pi_apply i.1)).aemeasurable

private theorem map_pair_of_disjoint_support {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] (η ξ : Measure ℝ) [IsProbabilityMeasure η]
    [IsProbabilityMeasure ξ] (S T : Set Address) (hST : Disjoint S T)
    (F : (Address → ℝ × ℝ) → γ) (G : (Address → ℝ × ℝ) → δ)
    (F' : (S → ℝ × ℝ) → γ) (G' : (T → ℝ × ℝ) → δ)
    (hF' : Measurable F') (hG' : Measurable G')
    (hF : ∀ c, F c = F' (fun i : S => c i.1))
    (hG : ∀ c, G c = G' (fun i : T => c i.1)) :
    (Measure.infinitePi fun _ : Address => η.prod ξ).map (fun c => (F c, G c)) =
      ((Measure.infinitePi fun _ : Address => η.prod ξ).map F).prod
        ((Measure.infinitePi fun _ : Address => η.prod ξ).map G) := by
  calc
    _ = (Measure.infinitePi fun _ : Address => η.prod ξ).map
        (fun c => (F' (fun i : S => c i.1), G' (fun i : T => c i.1))) := by
      apply Measure.map_congr
      filter_upwards [] with c
      rw [hF, hG]
    _ = _ := by
      rw [map_pair_restrict η ξ S T hST F' G' hF' hG']
      congr 1 <;> apply Measure.map_congr <;> filter_upwards [] with c
      · rw [hF]
      · rw [hG]

end BGW.BranchingRandomWalk.ChaseEscapeCTMCAuxFiniteSet
