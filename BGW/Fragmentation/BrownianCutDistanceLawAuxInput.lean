/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs

/-!
# Measurability of the ordinary Brownian and Cayley input matrices
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem measurable_codedExcursion : Measurable codedExcursion :=
  by
  unfold codedExcursion
  exact (continuous_const_smul (2 : ℝ) :
    Continuous (fun e : C(unitInterval, ℝ) => (2 : ℝ) • e)).measurable

private def rootedTime (v : ℕ → unitInterval) : ℕ → unitInterval
  | 0 => 0
  | j + 1 => v j

private theorem measurable_rootedTime (j : ℕ) :
    Measurable (fun v => rootedTime v j) := by
  cases j with
  | zero => exact measurable_const
  | succ j => exact measurable_pi_apply j

private theorem codedMarks_eq_projection (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (j : ℕ) :
    codedMarks e v j = Coding.projection (codedExcursion e) (rootedTime v j) := by
  cases j with
  | zero => rw [codedMarks_zero]; rfl
  | succ j => rw [codedMarks_succ]; rfl

/-- Entrywise, the shifted matrix is the coded distance at consecutive iid coding times. -/
@[simp] theorem brownianShiftedInputMatrix_apply (m : ℕ) (e : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (i j : Fin (m + 1)) :
    brownianShiftedInputMatrix m e v i j =
      Coding.codingDist (codedExcursion e) (v i.val) (v j.val) := by
  exact Coding.dist_projection _ _ _

/-- The rooted ordinary matrix map is measurable on fixed coding coordinates. -/
theorem measurable_brownianRootedInputMatrix (m : ℕ) :
    Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      brownianRootedInputMatrix m z.1 z.2) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [brownianRootedInputMatrix, distanceMatrix, codedMarks_eq_projection,
    Coding.dist_projection]
  exact BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    ((measurable_codedExcursion.comp measurable_fst).prodMk
      (((measurable_rootedTime i.val).comp measurable_snd).prodMk
        ((measurable_rootedTime j.val).comp measurable_snd)))

/-- The shifted ordinary matrix map is measurable on fixed coding coordinates. -/
theorem measurable_brownianShiftedInputMatrix (m : ℕ) :
    Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      brownianShiftedInputMatrix m z.1 z.2) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [brownianShiftedInputMatrix_apply]
  have hi : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) => z.2 i.val) :=
    (measurable_pi_apply i.val).comp measurable_snd
  have hj : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) => z.2 j.val) :=
    (measurable_pi_apply j.val).comp measurable_snd
  exact BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    ((measurable_codedExcursion.comp measurable_fst).prodMk (hi.prodMk hj))

/-- The finite rooted input matrix is measurable in the discrete tree and vertex coordinates. -/
theorem measurable_cayleyRootedInputMatrix {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Measurable (cayleyRootedInputMatrix (m := m) hn) := by
  let g (z : LabelledTree n × (Fin m → Fin n)) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i j => scaledCayleyDistance z.1 (Fin.cases ⟨0, hn⟩ z.2 i) (Fin.cases ⟨0, hn⟩ z.2 j)
  have hproj : Measurable (fun x : CayleyMarkedInput n m => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  change Measurable (g ∘ fun x : CayleyMarkedInput n m => (x.1, x.2.1))
  have hg : Measurable g := measurable_of_countable g
  exact hg.comp hproj

/-- The finite all-iid input matrix is measurable in the discrete tree and vertex coordinates.
The positive-size premise is retained for the Cayley probability law.
Measurability itself follows from countability for every size. -/
@[nolint unusedArguments]
theorem measurable_cayleyIIDInputMatrix {n : ℕ} (_hn : 0 < n) (m : ℕ) :
    Measurable (cayleyIIDInputMatrix (n := n) (m := m)) := by
  let g (z : LabelledTree n × (Fin m → Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
    fun i j => scaledCayleyDistance z.1 (z.2 i) (z.2 j)
  have hproj : Measurable (fun x : CayleyMarkedInput n m => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  change Measurable (g ∘ fun x : CayleyMarkedInput n m => (x.1, x.2.1))
  have hg : Measurable g := measurable_of_countable g
  exact hg.comp hproj

/-- The product of two finite uniform laws is uniform on the product. -/
theorem BrownianCutDistanceLaw.uniformProduct {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] :
    (Measure.uniformOfFinset (Finset.univ : Finset A)).prod
      (Measure.uniformOfFinset (Finset.univ : Finset B)) =
        Measure.uniformOfFinset (Finset.univ : Finset (A × B)) := by
  apply Measure.ext_of_singleton
  rintro ⟨a, b⟩
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, Set.singleton_prod_singleton]
  simp only [Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
    Finset.card_univ]
  rw [Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]

/-- A uniform rooted Cayley tree has an independently uniform root label given the
unrooted labelled tree. At size zero both measures are zero. -/
private theorem uniformRootedCayleyLaw_eq_prod (n : ℕ) :
    uniformRootedCayleyLaw n =
      (uniformCayleyLaw n).prod (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  exact BrownianCutDistanceLaw.uniformProduct.symm

private def markedMarginal (n m : ℕ) : Measure (LabelledTree n × (Fin m → Fin n)) :=
  (uniformCayleyLaw n).prod
    (Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))))

private theorem uniformMarksProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

private theorem markedMarginal_uniform {n : ℕ} (hn : 0 < n) (m : ℕ) :
    markedMarginal n m = Measure.uniformOfFinset Finset.univ := by
  let := uniformMarksProbability hn
  have he : (Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))))
      = Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n)) := by
    apply Measure.ext_of_singleton
    intro x
    simp only [Measure.pi_singleton, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
      ite_true, Finset.card_univ, Fintype.card_fin, Finset.prod_const, Fintype.card_fun,
      Nat.cast_pow, ENNReal.inv_pow]
  unfold markedMarginal uniformCayleyLaw
  rw [he, BrownianCutDistanceLaw.uniformProduct]

private theorem markedInputMeasure_map_discardClocks {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (cayleyMarkedInputMeasure n m).map (fun x => (x.1, x.2.1)) = markedMarginal n m := by
  have hr : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  let := isProbabilityMeasure_cayleyClockSourceLaw n hr
  unfold cayleyMarkedInputMeasure markedMarginal
  rw [show (fun x : CayleyMarkedInput n m => (x.1, x.2.1)) = Prod.map id Prod.fst from rfl,
    ← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul]

private theorem map_uniformEquiv {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (e : A ≃ B) :
    (Measure.uniformOfFinset (Finset.univ : Finset A)).map e = Measure.uniformOfFinset Finset.univ
    := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _)]
  rw [show e ⁻¹' {b} = {e.symm b} from by
    ext x
    exact e.eq_symm_apply.symm]
  simp [Measure.uniformOfFinset_apply_singleton, Fintype.card_congr e]

private def markedRootSwap {n m : ℕ} (hn : 0 < n)
    (x : LabelledTree n × (Fin (m + 1) → Fin n)) : LabelledTree n × (Fin (m + 1) → Fin n) :=
  (relabelRootToZero (x.1, x.2 0),
    Fin.cons (x.2 0) (fun j => Equiv.swap (x.2 0) ⟨0, hn⟩ (x.2 j.succ)))

private theorem markedRootSwap_involutive {n m : ℕ} (hn : 0 < n) :
    Function.Involutive (markedRootSwap (m := m) hn) := by
  intro z
  apply Prod.ext
  · apply Subtype.ext
    ext i j
    simp [markedRootSwap, relabelRootToZero, Equiv.swap_apply_self]
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [markedRootSwap, Equiv.swap_apply_self]

private theorem markedMarginal_map_tail {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (markedMarginal n (m + 1)).map (fun x => (x.1, Fin.tail x.2)) = markedMarginal n m := by
  let U := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let : IsProbabilityMeasure U := uniformMarksProbability hn
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin n) 0
  have he : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) => U))
      (U.prod (Measure.pi (fun _ : Fin m => U))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => U) 0
  have hTail : Measurable (Fin.tail : (Fin (m + 1) → Fin n) → Fin m → Fin n) :=
    measurable_snd.comp e.measurable
  have hmap : (Measure.pi (fun _ : Fin (m + 1) => U)).map Fin.tail =
      Measure.pi (fun _ : Fin m => U) := by
    change (Measure.pi (fun _ : Fin (m + 1) => U)).map (Prod.snd ∘ e) = _
    rw [← Measure.map_map measurable_snd e.measurable, he.map_eq,
      (measurePreserving_snd (μ := U) (ν := Measure.pi (fun _ : Fin m => U))).map_eq]
  unfold markedMarginal
  change _ = (uniformCayleyLaw n).prod (Measure.pi (fun _ : Fin m => U))
  change ((uniformCayleyLaw n).prod (Measure.pi (fun _ : Fin (m + 1) => U))).map
    (Prod.map id Fin.tail) = _
  rw [← Measure.map_prod_map _ _ measurable_id hTail, Measure.map_id, hmap]

private theorem dist_relabel {n : ℕ} {G H : SimpleGraph (Fin n)}
    (hG : G.Connected) (hH : H.Connected) (e : G ≃g H) (i j : Fin n) :
    H.dist (e i) (e j) = G.dist i j := by
  have leOf {S T : SimpleGraph (Fin n)}
      (hS : S.Connected) (φ : S →g T) (v w : Fin n) :
      T.dist (φ v) (φ w) ≤ S.dist v w := by
    obtain ⟨p, hp⟩ := hS.exists_walk_length_eq_dist v w
    simpa only [SimpleGraph.Walk.length_map, hp] using (SimpleGraph.dist_le (p.map φ))
  have h := leOf hH e.symm.toHom (e i) (e j)
  change G.dist (e.symm (e i)) (e.symm (e j)) ≤ H.dist (e i) (e j) at h
  exact le_antisymm (leOf hG e.toHom i j) (by simpa only [RelIso.symm_apply_apply] using h)

/-- Randomizing label zero by a common relabelling gives the iid matrix law, including
collisions between the original root and the other marks. -/
theorem cayleyRootedInputMatrix_law_eq_iid {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (cayleyMarkedInputLaw hn m).map (cayleyRootedInputMatrix hn) =
      (cayleyMarkedInputLaw hn (m + 1)).map cayleyIIDInputMatrix := by
  let A := LabelledTree n × (Fin (m + 1) → Fin n)
  let B := LabelledTree n × (Fin m → Fin n)
  let e : A ≃ A := (markedRootSwap_involutive (m := m) hn).toPerm _
  let drop (x : A) : B := (x.1, Fin.tail x.2)
  let R (x : B) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    cayleyRootedInputMatrix hn (x.1, x.2, fun _ => 0)
  let I (x : A) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    cayleyIIDInputMatrix (x.1, x.2, fun _ => 0)
  have he : (markedMarginal n (m + 1)).map e = markedMarginal n (m + 1) := by
    rw [markedMarginal_uniform hn, map_uniformEquiv e]
  have hRID : (R ∘ drop) ∘ e = I := by
    funext x i j
    let σ := Equiv.swap (x.2 0) (⟨0, hn⟩ : Fin n)
    let T := relabelRootToZero (x.1, x.2 0)
    have hσ (i : Fin (m + 1)) :
        σ (cayleyRootedMarks hn ((drop (e x)).1, (drop (e x)).2, fun _ => 0) i) = x.2 i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Equiv.swap_apply_right _ _
      · change σ (σ (x.2 _)) = _
        exact Equiv.swap_apply_self _ _ _
    let φ : T.1 ≃g x.1.1 := SimpleGraph.Iso.comap σ x.1.1
    simp only [Function.comp_apply, R, I, cayleyRootedInputMatrix, cayleyIIDInputMatrix,
      scaledCayleyDistance]
    change ((T.1.dist _ _ : ℕ) : ℝ) / Real.sqrt n =
      ((x.1.1.dist (x.2 i) (x.2 j) : ℕ) : ℝ) / Real.sqrt n
    rw [← dist_relabel T.2.connected x.1.2.connected φ]
    change ((x.1.1.dist (σ _) (σ _) : ℕ) : ℝ) / Real.sqrt n = _
    rw [hσ, hσ]
  apply ProbabilityMeasure.toMeasure_injective
  change (cayleyMarkedInputMeasure n m).map (R ∘ fun x => (x.1, x.2.1)) =
    (cayleyMarkedInputMeasure n (m + 1)).map (I ∘ fun x => (x.1, x.2.1))
  rw [← Measure.map_map (measurable_of_countable R) (measurable_fst.prodMk measurable_snd.fst),
    ← Measure.map_map (measurable_of_countable I) (measurable_fst.prodMk measurable_snd.fst),
    markedInputMeasure_map_discardClocks hn, markedInputMeasure_map_discardClocks hn,
    ← markedMarginal_map_tail hn m,
    Measure.map_map (measurable_of_countable R) (measurable_of_countable drop)]
  conv_lhs => rw [← he]
  rw [Measure.map_map ((measurable_of_countable R).comp (measurable_of_countable drop))
      (measurable_of_countable e), hRID]

private theorem map_infinitePi_prefix {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun (v : ℕ → X) (i : Fin m) => v i.val) = Measure.pi (fun _ : Fin m => μ) := by
  let S := Finset.range m
  let e : Fin m ≃ S :=
    { toFun := fun j => ⟨j, Finset.mem_range.mpr j.isLt⟩
      invFun := fun j => ⟨j, Finset.mem_range.mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => X) e.symm
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (E ∘ S.restrict) = _
  rw [← Measure.map_map E.measurable (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => μ)

private theorem map_brownianShifted_fixed (m : ℕ) (e : C(unitInterval, ℝ)) :
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map
      (fun v => show (Fin (m + 1) → Fin (m + 1) → ℝ) from
        brownianShiftedInputMatrix m e v) =
      (iidDistanceLawOn (Coding.mass (codedExcursion e)) (m + 1)).toMeasure := by
  let g := codedExcursion e
  let f (v : ℕ → unitInterval) (i : Fin (m + 1)) := v i.val
  let p (z : Fin (m + 1) → unitInterval) (i : Fin (m + 1)) := Coding.projection g (z i)
  have hf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hp : Measurable p := Measurable.of_eval fun i =>
    (Coding.measurable_projection g).comp (measurable_pi_apply i)
  change _ = (Measure.pi (fun _ : Fin (m + 1) => (Coding.mass g : Measure (Coding.Space g)))).map
      (distanceMatrix (m + 1))
  change (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map
    (distanceMatrix (m + 1) ∘ p ∘ f) = _
  rw [← Measure.map_map (continuous_distanceMatrix (m + 1)).measurable (hp.comp hf),
    ← Measure.map_map hp hf, map_infinitePi_prefix]
  congr 1
  exact Measure.pi_map_pi (fun _ => (Coding.measurable_projection g).aemeasurable)

/-- Weak-law evaluation is measurable as a map to Giry measures. -/
theorem BrownianCutDistanceLaw.Annealed.measurable_weakLaw_toMeasure {E : Type*} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [HasOuterApproxClosed E] :
    @Measurable (ProbabilityMeasure E) (Measure E) (borel _) inferInstance
      (fun μ => (μ : Measure E)) := by
  let : MeasurableSpace (ProbabilityMeasure E) := borel _
  let : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hb : @MeasurableSet E (borel E) S := BorelSpace.measurable_eq (α := E) ▸ hS
  induction S, hb using MeasurableSpace.induction_on_inter
    (borel_eq_generateFrom_isClosed (α := E)) isPiSystem_isClosed with
  | empty => simp
  | basic F hF =>
    apply UpperSemicontinuous.measurable
    rw [upperSemicontinuous_iff_limsup_le]
    intro μ
    exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hF
  | compl F hF ih =>
    have hm : MeasurableSet F := BorelSpace.measurable_eq (α := E).symm ▸ hF
    simp_rw [measure_compl hm (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub (ih hm)
  | iUnion f hd hf ih =>
    have hm n : MeasurableSet (f n) := BorelSpace.measurable_eq (α := E).symm ▸ hf n
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum (fun n => ih n (hm n))

/-- The shifted ordinary matrix law is iid sampling from the unrooted measured Brownian CRT.
This is the quotient-space interface used by the all-iid contour limit. -/
theorem brownianShiftedInputMatrix_law_eq_sampled (m : ℕ) :
    brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
      show (Fin (m + 1) → Fin (m + 1) → ℝ) from brownianShiftedInputMatrix m z.1 z.2) =
      (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot).toMeasure.bind
        (fun X => (MeasuredGHSpace.sampledDistanceLaw (m + 1) X).toMeasure) := by
  let μ := (VervaatBridge.law : Measure C(unitInterval, ℝ))
  let ν := Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
  let F (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) :
      Fin (m + 1) → Fin (m + 1) → ℝ :=
    brownianShiftedInputMatrix m z.1 z.2
  let J (e : C(unitInterval, ℝ)) :=
    RootedMeasuredGHSpace.forgetRoot (Coding.rootedMeasuredGHSpace (codedExcursion e))
  let L (X : MeasuredGHSpace) := (MeasuredGHSpace.sampledDistanceLaw (m + 1) X).toMeasure
  have hJ : Measurable J :=
    RootedMeasuredGHSpace.measurable_forgetRoot.comp
      (Coding.measurable_rootedMeasuredGHSpace.comp measurable_codedExcursion)
  have hL : Measurable L :=
    BrownianCutDistanceLaw.Annealed.measurable_weakLaw_toMeasure.comp
      (MeasuredGHSpace.measurable_sampledDistanceLaw (m + 1))
  have hmap : (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot).toMeasure =
      μ.map J := by
    rw [VervaatBridge.treeLaw_eq_map]
    exact Measure.map_map RootedMeasuredGHSpace.measurable_forgetRoot
      (Coding.measurable_rootedMeasuredGHSpace.comp measurable_codedExcursion)
  change (μ.prod ν).map F =
    (VervaatBridge.treeLaw.map RootedMeasuredGHSpace.forgetRoot).toMeasure.bind L
  rw [hmap]
  apply Measure.ext
  intro S hS
  have hF : Measurable F := measurable_brownianShiftedInputMatrix m
  have hLS : Measurable (fun X => L X S) := (Measure.measurable_coe hS).comp hL
  rw [Measure.map_apply hF hS, Measure.prod_apply (hF hS),
    Measure.bind_apply hS hL.aemeasurable, lintegral_map hLS hJ]
  apply lintegral_congr
  intro e
  have hme : Measurable (fun v => F (e, v)) := hF.comp measurable_prodMk_left
  change ν ((fun v => F (e, v)) ⁻¹' S) = _
  rw [← Measure.map_apply hme hS]
  change ((Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).map
    (fun v => show (Fin (m + 1) → Fin (m + 1) → ℝ) from
      brownianShiftedInputMatrix m e v)) S = _
  rw [map_brownianShifted_fixed]
  rfl

namespace BrownianCutDistanceLaw

/-- The distance to the independent probe is measurable in the coding coordinates. -/
theorem measurable_distanceToProbe (i : ℕ) : Measurable (brownianDistanceToProbe i) := by
  change Measurable (fun z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval =>
    dist (codedMarks z.1.1 z.1.2 i) (Coding.projection (codedExcursion z.1.1) z.2))
  simp only [codedMarks_eq_projection, Coding.dist_projection]
  exact BrownianCutDistanceLaw.continuous_codingDistance.measurable.comp
    ((measurable_codedExcursion.comp measurable_fst.fst).prodMk
      (((measurable_rootedTime i).comp measurable_fst.snd).prodMk measurable_snd))

end BrownianCutDistanceLaw

end

end BGW.Fragmentation
