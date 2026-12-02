/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
import all BGW.Laminations.UniformlyEmbeddedTreeAuxJumps
import all BGW.Laminations.UniformlyEmbeddedTreeAuxProduct
import Mathlib.Probability.Independence.InfinitePi

/-!
# Shared uniforms and conditional corner laws

The matched jumps reuse limit uniforms, while fresh coordinates supply the remaining corners.
Conditioning on the input paths gives the independent uniform corner law at each size.
-/

open Set MeasureTheory ProbabilityTheory
open BGW BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

/-- The shared probability space: one uniform for every enumerated limiting jump and fresh
uniforms for every vertex at every size. -/
private noncomputable def matchedJumpUniformLaw (q : ℕ → ℕ) :
    Measure ((ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)) :=
  (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
    (Measure.infinitePi fun k : ℕ =>
      Measure.pi fun _ : Fin (q k) => (volume : Measure unitInterval))

open scoped Classical in
/-- Reuse the uniform of the unique matched jump at a matched vertex and use a fresh coordinate
at every unmatched vertex. -/
private noncomputable def matchedCornerTimes {q : ℕ → ℕ}
    (matching : ℕ → (k : ℕ) → Option (Fin (q k))) (jumpUniform : ℕ → unitInterval)
    (fresh : (k : ℕ) → Fin (q k) → unitInterval) (k : ℕ) (j : Fin (q k)) : unitInterval :=
  if h : ∃ r, matching r k = some j then jumpUniform h.choose else fresh k j

private theorem measurable_matchedCornerTimes {Ω : Type*} [MeasurableSpace Ω]
    {q : ℕ → ℕ} (k : ℕ) (M : Ω → ℕ → (m : ℕ) → Option (Fin (q m)))
    (hM : ∀ r j, MeasurableSet {p | M p r k = some j})
    (hinj : ∀ p r r' j, M p r k = some j → M p r' k = some j → r = r') :
    Measurable (fun p : Ω ×
        ((ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)) =>
      matchedCornerTimes (M p.1) p.2.1 p.2.2 k) := by
  classical
  let U := (ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)
  apply measurable_pi_iff.mpr
  intro j
  let E (r : ℕ) : Set (Ω × U) := {p | M p.1 r k = some j}
  have hE (r : ℕ) : MeasurableSet (E r) := measurable_fst (hM r j)
  let C : ℕ → Ω × U → unitInterval
    | 0 => fun p => p.2.2 k j
    | r + 1 => fun p => p.2.1 r
  let A : ℕ → Set (Ω × U)
    | 0 => (⋃ r, E r)ᶜ
    | r + 1 => E r
  let _ (r : ℕ) : DecidablePred (fun p => p ∈ A r) := Classical.decPred _
  have hC (r : ℕ) : Measurable (C r) := by
    cases r with
    | zero =>
      have hV : Measurable (fun p : Ω × U => p.2.2) :=
        measurable_snd.comp measurable_snd
      have hkV : Measurable (fun p : Ω × U => p.2.2 k) :=
        (measurable_pi_apply k).comp hV
      exact (measurable_pi_apply j).comp hkV
    | succ r =>
      exact (measurable_pi_apply r).comp (measurable_fst.comp measurable_snd)
  have hA (r : ℕ) : MeasurableSet (A r) := by
    cases r with
    | zero => exact (MeasurableSet.iUnion hE).compl
    | succ r => exact hE r
  have hcover (p : Ω × U) : ∃ r, p ∈ A r := by
    by_cases h : ∃ r, M p.1 r k = some j
    · obtain ⟨r, hr⟩ := h
      exact ⟨r + 1, hr⟩
    · refine ⟨0, fun hp => h ?_⟩
      obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hp
      exact ⟨r, hr⟩
  have hEq : (fun p : Ω × U => matchedCornerTimes (M p.1) p.2.1 p.2.2 k j) =
      fun p => C (Nat.find (hcover p)) p := by
    funext p
    cases hr : Nat.find (hcover p) with
    | zero =>
      have hp : p ∈ A 0 := by simpa only [hr] using Nat.find_spec (hcover p)
      have hn : ¬ ∃ r, M p.1 r k = some j := fun ⟨r, h⟩ =>
        hp (Set.mem_iUnion.mpr ⟨r, h⟩)
      simp [C, matchedCornerTimes, hn]
    | succ r =>
      have hp : p ∈ A (r + 1) := by simpa only [hr] using Nat.find_spec (hcover p)
      have hrmatch : M p.1 r k = some j := hp
      have h : ∃ r, M p.1 r k = some j := ⟨r, hrmatch⟩
      have heq : h.choose = r :=
        hinj p.1 _ _ _ h.choose_spec hrmatch
      simp [C, matchedCornerTimes, h, heq]
  rw [hEq]
  exact Measurable.find (p := fun r p => p ∈ A r) hC hA hcover

private theorem map_matchedCornerTimes_quantileCorners {q : ℕ → ℕ}
    {X : Type*} [MeasurableSpace X] (obs : PlaneTree → X)
    (P : Measure (D 1 ℝ × (ℕ → PlaneTree)))
    (B : ℕ → ℝ) (k : ℕ) :
    Measurable (fun p : (D 1 ℝ × (ℕ → PlaneTree)) ×
        ((ℕ → unitInterval) × ((k : ℕ) → Fin (q k) → unitInterval)) =>
      let w := fun m => stepPath (p.1.2 m).increments (B m)
      (obs (p.1.2 k), quantileCorners (p.1.2 k)
        (matchedCornerTimes (matchedJumpSelection (p.1.1, w)) p.2.1 p.2.2 k))) ∧
    (P.prod (matchedJumpUniformLaw q)).map (fun p =>
      let w := fun m => stepPath (p.1.2 m).increments (B m)
      (obs (p.1.2 k), quantileCorners (p.1.2 k)
        (matchedCornerTimes (matchedJumpSelection (p.1.1, w)) p.2.1 p.2.2 k))) =
      (P.map (fun p => p.2 k)).bind (fun t =>
        (uniformLeftCornerLaw t (q k)).map (fun corners =>
          (obs t, corners))) := by
  classical
  let Ω := D 1 ℝ × (ℕ → PlaneTree)
  let U := (ℕ → unitInterval) × ((m : ℕ) → Fin (q m) → unitInterval)
  let ν := matchedJumpUniformLaw q
  let trees : Ω → PlaneTree := fun p => p.2 k
  let walk (m : ℕ) (t : PlaneTree) := stepPath t.increments (B m)
  let paths : Ω → D 1 ℝ × (ℕ → D 1 ℝ) :=
    fun p => (p.1, fun m => walk m (p.2 m))
  let M (p : Ω) := matchedJumpSelection (q := q) (paths p)
  let times (p : Ω) (u : U) := matchedCornerTimes (M p) u.1 u.2 k
  let G (t : PlaneTree) (c : Fin (q k) → ℕ) := (obs t, c)
  let Q (t : PlaneTree) (u : Fin (q k) → unitInterval) := quantileCorners t u
  let kernel (t : PlaneTree) := (uniformLeftCornerLaw t (q k)).map (G t)
  let F : Ω × U → X × (Fin (q k) → ℕ) :=
    fun p => G (trees p.1) (Q (trees p.1) (times p.1 p.2))
  let _ : IsProbabilityMeasure ν := by dsimp [ν, matchedJumpUniformLaw]; infer_instance
  have htrees : Measurable trees := (measurable_pi_apply k).comp measurable_snd
  have hwalk (m : ℕ) : Measurable (walk m) := measurable_from_top
  have hpaths : Measurable paths :=
    measurable_fst.prodMk (measurable_pi_iff.mpr fun m =>
      (hwalk m).comp ((measurable_pi_apply m).comp measurable_snd))
  have htimes : Measurable (fun p : Ω × U => times p.1 p.2) :=
    measurable_matchedCornerTimes k M
      (fun r j => hpaths (measurable_matchedJumpSelection q r k
        (show @MeasurableSet _ ⊤ {some j} from trivial)))
      (fun p => matchedJumpSelection_inj (paths p) k)
  have hQ : Measurable (fun z : PlaneTree × (Fin (q k) → unitInterval) => Q z.1 z.2) := by
    apply measurable_pi_iff.mpr
    intro j
    by_cases hj : j.1 = 0
    · simpa only [Q, quantileCorners, hj, ite_true] using
        (measurable_const : Measurable
          (fun _ : PlaneTree × (Fin (q k) → unitInterval) => (0 : ℕ)))
    · simp only [Q, quantileCorners, hj, ite_false]
      have hJ : Measurable (fun z : ℕ × unitInterval => quantileCorner z.1 z.2) :=
        measurable_from_prod_countable_right measurable_quantileCorner
      have hd : Measurable (fun t : PlaneTree => t.degrees.getD j.1 0) := measurable_from_top
      exact hJ.comp ((hd.comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
  have hF : Measurable F :=
    ((show Measurable obs from measurable_from_top).comp (htrees.comp measurable_fst)).prodMk
      (hQ.comp ((htrees.comp measurable_fst).prodMk htimes))
  let project : U → (ℕ → unitInterval) × (Fin (q k) → unitInterval) :=
    Prod.map id (fun u => u k)
  have hproj : Measurable project := measurable_fst.prodMk
    ((measurable_pi_apply k).comp measurable_snd)
  have hprojLaw : ν.map project =
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : Fin (q k) => (volume : Measure unitInterval)) := by
    dsimp only [ν, matchedJumpUniformLaw, project]
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply k),
      Measure.map_id, Measure.infinitePi_map_eval]
  have htimeLaw (p : Ω) :
      Measurable (times p) ∧
        ν.map (times p) = Measure.pi (fun _ : Fin (q k) => (volume : Measure unitInterval)) := by
    let f : (ℕ → unitInterval) × (Fin (q k) → unitInterval) →
        (Fin (q k) → unitInterval) :=
      fun z j => if h : ∃ r, M p r k = some j then z.1 h.choose else z.2 j
    have hf : Measurable f := by
      apply measurable_pi_iff.mpr
      intro j
      dsimp only [f]
      split_ifs
      · exact (measurable_pi_apply _).comp measurable_fst
      · exact (measurable_pi_apply j).comp measurable_snd
    refine ⟨hf.comp hproj, ?_⟩
    change ν.map (f ∘ project) = _
    rw [← Measure.map_map hf hproj, hprojLaw]
    exact map_mixed_unitInterval_uniform (fun r => M p r k)
  have hsection (p : Ω) : ν.map (fun u => F (p, u)) = kernel (trees p) := by
    have hG : Measurable (G (trees p)) := measurable_const.prodMk measurable_id
    have hQt : Measurable (Q (trees p)) := hQ.comp measurable_prodMk_left
    have hT := (htimeLaw p).1
    change ν.map (G (trees p) ∘ Q (trees p) ∘ times p) = _
    rw [← Measure.map_map hG (hQt.comp hT), ← Measure.map_map hQt hT, (htimeLaw p).2,
      map_quantileCorners_volume]
  have hkernel : Measurable kernel := measurable_from_top
  refine ⟨hF, ?_⟩
  change (P.prod ν).map F = (P.map trees).bind kernel
  ext1 S hS
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS),
    Measure.bind_apply hS hkernel.aemeasurable,
    lintegral_map (f := fun t : PlaneTree => kernel t S)
      ((Measure.measurable_coe hS).comp hkernel) htrees]
  apply lintegral_congr
  intro p
  have hFp : Measurable (fun (u : U) => F (p, u)) :=
    Measurable.of_uncurry_left (f := fun p u => F (p, u)) (x := p) hF
  change ν ((fun u => F (p, u)) ⁻¹' S) = kernel (trees p) S
  rw [← Measure.map_apply hFp hS, hsection p]

/-- On the product of a coupled limit/tree law with independent uniforms, selecting from the
limit and walk paths gives the joint walk/corner law obtained by mixing the conditional product
corner laws of [KortchemskiMarzouk2015]. The proof does not use that `P` is a probability
measure; the instance is kept because the statement is about the coupled probability law
of the limit path and the trees. -/
@[nolint unusedArguments]
private theorem map_matchedCornerTimes_walk_quantileCorners {q : ℕ → ℕ}
    (P : Measure (D 1 ℝ × (ℕ → PlaneTree))) [_hP : IsProbabilityMeasure P]
    (B : ℕ → ℝ) (k : ℕ) :
    (P.prod (matchedJumpUniformLaw q)).map (fun p =>
      let w := fun m => stepPath (p.1.2 m).increments (B m)
      (w k, quantileCorners (p.1.2 k)
        (matchedCornerTimes (matchedJumpSelection (p.1.1, w)) p.2.1 p.2.2 k))) =
      (P.map (fun p => p.2 k)).bind (fun t =>
        (uniformLeftCornerLaw t (q k)).map (fun corners =>
          (stepPath t.increments (B k), corners))) := by
  exact (map_matchedCornerTimes_quantileCorners (fun t => stepPath t.increments (B k))
    P B k).2

end

end BGW.Laminations
