/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxDefs
import BGW.Fragmentation.BrownianCutDistanceLawAuxInput

/-!
# Appending independent probes to the rooted input
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw

open Set MeasureTheory BGW.Combinatorics BGW.ContinuumTrees
open BGW.Combinatorics.CayleyPairDistance
open scoped ENNReal NNReal unitInterval BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem measurePreserving_finAppend {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsFiniteMeasure μ] (m r : ℕ) :
    MeasurePreserving (fun z : (Fin m → U) × (Fin r → U) => Fin.append z.1 z.2)
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin r => μ))
      (Measure.pi fun _ : Fin (m + r) => μ) := by
  let X : Fin m ⊕ Fin r → Type _ := fun _ => U
  have h := (measurePreserving_piCongrLeft (fun _ : Fin (m + r) => μ)
    (finSumFinEquiv : Fin m ⊕ Fin r ≃ Fin (m + r))).comp
    (measurePreserving_sumPiEquivProdPi_symm (X := X) (fun _ => μ))
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + r) => U)
      finSumFinEquiv) ∘ (MeasurableEquiv.sumPiEquivProdPi X).symm =
      (fun z : (Fin m → U) × (Fin r → U) => Fin.append z.1 z.2) := by
    funext z i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [← finSumFinEquiv_apply_left, Function.comp_apply,
        MeasurableEquiv.piCongrLeft_apply_apply, finSumFinEquiv_apply_left, Fin.append_left]
      rfl
    · rw [← finSumFinEquiv_apply_right, Function.comp_apply,
        MeasurableEquiv.piCongrLeft_apply_apply, finSumFinEquiv_apply_right, Fin.append_right]
      rfl
  rw [← he]
  exact h

/-- Append fresh iid labels while retaining the original tree and clock field. -/
def appendCayleyProbes {n m r : ℕ} (x : CayleyMarkedInput n m) (u : Fin r → Fin n) :
    CayleyMarkedInput n (m + r) :=
  (x.1, Fin.append x.2.1 u, x.2.2)

/-- Appending independent uniform labels gives the source law at the longer prefix. -/
theorem measurePreserving_appendCayleyProbes {n : ℕ} (hn : 0 < n) (m r : ℕ) :
    MeasurePreserving (fun z : CayleyMarkedInput n m × (Fin r → Fin n) =>
      appendCayleyProbes z.1 z.2)
      ((cayleyMarkedInputMeasure n m).prod (Measure.pi fun _ : Fin r =>
        Measure.uniformOfFinset (Finset.univ : Finset (Fin n))))
      (cayleyMarkedInputMeasure n (m + r)) := by
  let μ := uniformCayleyLaw n
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformCayleyLaw hn
  let ρ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let _ : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)⟩
  let κ := cayleyClockSourceLaw n (1 / Real.sqrt n)
  let _ : IsProbabilityMeasure κ :=
    isProbabilityMeasure_cayleyClockSourceLaw n (by positivity : 0 < 1 / Real.sqrt n)
  let V (m : ℕ) := Measure.pi fun _ : Fin m => ρ
  let _ (m : ℕ) : IsProbabilityMeasure (V m) := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : Fin m => ρ))
  have h₁ := measurePreserving_prodAssoc μ ((V m).prod κ) (V r)
  have hswap := Measure.measurePreserving_swap (μ := κ) (ν := V r)
  have h₂ := ((MeasurePreserving.id (V m)).prod hswap).comp
    (measurePreserving_prodAssoc (V m) κ (V r))
  have ha := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (V m) (V r) κ)
  have h₃ := ((measurePreserving_finAppend ρ m r).prod (MeasurePreserving.id κ)).comp ha
  exact ((MeasurePreserving.id μ).prod (h₃.comp h₂)).comp h₁

/-- Insert the fresh coding times after the retained positive prefix of the iid sequence. -/
def insertJointProbeTimes (m : ℕ) {r : ℕ} (u : Fin r → unitInterval)
    (v : ℕ → unitInterval) (i : ℕ) : unitInterval :=
  if h : i < m then v i
  else if hi : i < m + r then u ⟨i - m, by omega⟩
  else v (i - r)

/-- The inserted sequence is measurable in the fresh and original coding times. -/
theorem measurable_insertJointProbeTimes (m r : ℕ) :
    Measurable (fun z : (Fin r → unitInterval) × (ℕ → unitInterval) =>
      insertJointProbeTimes m z.1 z.2) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i < m
  · simp only [insertJointProbeTimes, h, dite_true]
    exact (measurable_pi_apply i).comp measurable_snd
  · by_cases hi : i < m + r
    · simp only [insertJointProbeTimes, h, hi, dite_false, dite_true]
      exact (measurable_pi_apply (⟨i - m, by omega⟩ : Fin r)).comp measurable_fst
    · simp only [insertJointProbeTimes, h, hi, dite_false]
      exact (measurable_pi_apply (i - r)).comp measurable_snd

private theorem map_infinitePi_finPrefix {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map
      (fun (v : ℕ → U) (i : Fin m) => v i.val) = Measure.pi (fun _ : Fin m => μ) := by
  let S := Finset.range m
  let e : Fin m ≃ S :=
    { toFun := fun j => ⟨j, Finset.mem_range.mpr j.isLt⟩
      invFun := fun j => ⟨j, Finset.mem_range.mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin m => U) e.symm
  change (Measure.infinitePi (fun _ : ℕ => μ)).map (E ∘ S.restrict) = _
  rw [← Measure.map_map E.measurable (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => μ)

private theorem insertJointProbeTimes_prefix {m r : ℕ} (v : ℕ → unitInterval)
    (u : Fin r → unitInterval) :
    (fun i : Fin (m + r) => insertJointProbeTimes m u v i.val) =
      Fin.append (fun i : Fin m => v i.val) u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact dite_eq_left j.isLt
  · rw [Fin.append_right]
    have h₁ : ¬(Fin.natAdd m j).val < m := by simp
    rw [insertJointProbeTimes, dite_eq_right h₁, dite_eq_left (Fin.natAdd m j).isLt]
    congr 1
    exact Fin.ext (by simp)

private theorem map_insertJointProbeTimes_prefix (m r : ℕ) :
    (((Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval))).prod
      (Measure.pi fun _ : Fin r => (volume : Measure unitInterval))).map
        (fun (z : (ℕ → unitInterval) × (Fin r → unitInterval)) (i : Fin (m + r)) =>
          insertJointProbeTimes m z.2 z.1 i.val)) =
    Measure.pi (fun _ : Fin (m + r) => (volume : Measure unitInterval)) := by
  let μ : Measure unitInterval := volume
  let stream := Measure.infinitePi fun _ : ℕ => μ
  let V (q : ℕ) := Measure.pi fun _ : Fin q => μ
  let pref (v : ℕ → unitInterval) (i : Fin m) := v i.val
  have hpre : Measurable pref := Measurable.of_eval fun i => measurable_pi_apply i.val
  have hmap : MeasurePreserving pref stream (V m) := ⟨hpre, map_infinitePi_finPrefix μ m⟩
  have h := (measurePreserving_finAppend μ m r).comp (hmap.prod (MeasurePreserving.id (V r)))
  refine (Measure.map_congr (ae_of_all _ fun z => ?_)).trans h.map_eq
  exact insertJointProbeTimes_prefix z.1 z.2

private theorem rootedInputMatrix_of_prefix {m : ℕ} (e : C(unitInterval, ℝ))
    {v w : ℕ → unitInterval} (h : ∀ i : Fin m, v i.val = w i.val) :
    brownianRootedInputMatrix m e v = brownianRootedInputMatrix m e w := by
  have hm (i : Fin (m + 1)) : codedMarks e v i.val = codedMarks e w i.val := by
    refine Fin.cases rfl (fun j => ?_) i
    simp only [Fin.val_succ, codedMarks_succ, h j]
  funext i j
  change dist (codedMarks e v i.val) (codedMarks e v j.val) =
    dist (codedMarks e w i.val) (codedMarks e w j.val)
  rw [hm, hm]

/-- The Brownian rooted input matrix with independent inserted probes has the longer
iid input law, with the original excursion and shorter prefix retained. -/
private theorem map_brownianRootedInputMatrix_insertJointProbeTimes (m r : ℕ) :
    (brownianMarkCoordinatesLaw.toMeasure.prod
      (Measure.pi fun _ : Fin r => (volume : Measure unitInterval))).map
      (fun z => show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
        brownianRootedInputMatrix (m + r) z.1.1 (insertJointProbeTimes m z.2 z.1.2)) =
    brownianMarkCoordinatesLaw.toMeasure.map
      (fun z => show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
        brownianRootedInputMatrix (m + r) z.1 z.2) := by
  let E := (VervaatBridge.law : Measure C(unitInterval, ℝ))
  let μ : Measure unitInterval := volume
  let stream := Measure.infinitePi fun _ : ℕ => μ
  let U := Measure.pi fun _ : Fin r => μ
  let V := Measure.pi fun _ : Fin (m + r) => μ
  let pre (v : ℕ → unitInterval) (i : Fin (m + r)) := v i.val
  let extend (u : Fin (m + r) → unitInterval) (i : ℕ) :=
    if h : i < m + r then u ⟨i, h⟩ else 0
  have hextend : Measurable extend := Measurable.of_eval fun i => by
    by_cases hi : i < m + r
    · simpa only [extend, dite_eq_left hi] using
        (measurable_pi_apply (⟨i, hi⟩ : Fin (m + r)))
    · simpa only [extend, dite_eq_right hi] using
        (measurable_const (a := (0 : unitInterval)))
  let F (z : C(unitInterval, ℝ) × (Fin (m + r) → unitInterval)) :=
    show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
      brownianRootedInputMatrix (m + r) z.1 (extend z.2)
  have hF : Measurable F := (measurable_brownianRootedInputMatrix _).comp
    (measurable_fst.prodMk (hextend.comp measurable_snd))
  have hpre : MeasurePreserving pre stream V :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply i.val, map_infinitePi_finPrefix μ _⟩
  let insert (z : (ℕ → unitInterval) × (Fin r → unitInterval)) :=
    pre (insertJointProbeTimes m z.2 z.1)
  have hinsert : MeasurePreserving insert (stream.prod U) V :=
    ⟨hpre.measurable.comp ((measurable_insertJointProbeTimes m r).comp measurable_swap),
      map_insertJointProbeTimes_prefix m r⟩
  have hleft := ((MeasurePreserving.id E).prod hinsert).comp
    (measurePreserving_prodAssoc E stream U)
  have hright := (MeasurePreserving.id E).prod hpre
  change ((E.prod stream).prod U).map _ = (E.prod stream).map _
  calc
    _ = (E.prod V).map F := by
      rw [← hleft.map_eq, Measure.map_map hF hleft.measurable]
      apply Measure.map_congr (ae_of_all _ fun z => ?_)
      apply rootedInputMatrix_of_prefix
      intro i
      change insertJointProbeTimes m z.2 z.1.2 i.val =
        extend (fun j => insertJointProbeTimes m z.2 z.1.2 j.val) i.val
      simp only [extend, dite_eq_left i.isLt]
    _ = _ := by
      rw [← hright.map_eq, Measure.map_map hF hright.measurable]
      apply Measure.map_congr (ae_of_all _ fun z => ?_)
      apply rootedInputMatrix_of_prefix
      intro i
      change extend (fun j => z.2 j.val) i.val = z.2 i.val
      simp only [extend, dite_eq_left i.isLt]


/-- Restrict an enlarged rooted matrix to its retained prefix. -/
def restrictRootedInputMatrix {m r : ℕ} (D : Fin (m + r + 1) → Fin (m + r + 1) → ℝ) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  fun i j => D (Fin.castLE (by omega) i) (Fin.castLE (by omega) j)

/-- Restricting the rooted input matrix uses fixed continuous coordinate projections. -/
theorem continuous_restrictRootedInputMatrix (m r : ℕ) :
    Continuous (restrictRootedInputMatrix (m := m) (r := r)) :=
  continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply (Fin.castLE (by omega) j)).comp (continuous_apply (Fin.castLE (by omega) i))

/-- The Cayley labels in the original prefix are retained when appending probes. -/
theorem cayleyRootedMarks_appendCast {n m r : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m)
    (u : Fin r → Fin n) (i : Fin (m + 1)) :
    cayleyRootedMarks hn (appendCayleyProbes x u) (Fin.castLE (by omega) i) =
      cayleyRootedMarks hn x i := by
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.append_left _ _ j

/-- Each new Cayley label is in the positive slot assigned to that probe. -/
theorem cayleyRootedMarks_appendProbe {n m r : ℕ} (hn : 0 < n) (x : CayleyMarkedInput n m)
    (u : Fin r → Fin n) (i : Fin r) :
    cayleyRootedMarks hn (appendCayleyProbes x u) (Fin.natAdd m i).succ = u i :=
  Fin.append_right _ _ i

/-- The Brownian labels in the original prefix are retained when inserting probes. -/
theorem codedMarks_insertPrefix (m : ℕ) {r : ℕ} (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (u : Fin r → unitInterval) (i : Fin (m + 1)) :
    codedMarks f (insertJointProbeTimes m u v) i.val = codedMarks f v i.val := by
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Fin.val_succ, codedMarks_succ, insertJointProbeTimes, dite_eq_left j.isLt]

/-- Each new Brownian coding time is in the positive slot assigned to that probe. -/
theorem codedMarks_insertProbe (m : ℕ) {r : ℕ} (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (u : Fin r → unitInterval) (i : Fin r) :
    codedMarks f (insertJointProbeTimes m u v) (Fin.natAdd m i).succ.val =
      Coding.projection (codedExcursion f) (u i) := by
  simp only [Fin.val_succ, codedMarks_succ]
  congr 1
  have ht := congrFun (insertJointProbeTimes_prefix v u) (Fin.natAdd m i)
  rwa [Fin.append_right] at ht

/-- Restricting the augmented Cayley input matrix recovers the retained matrix. -/
theorem restrictRootedInputMatrix_cayley {n m r : ℕ} (hn : 0 < n)
    (x : CayleyMarkedInput n m) (u : Fin r → Fin n) :
    restrictRootedInputMatrix (m := m) (r := r)
      (cayleyRootedInputMatrix hn (appendCayleyProbes x u)) = cayleyRootedInputMatrix hn x := by
  funext i j
  change scaledCayleyDistance x.1
      (cayleyRootedMarks hn (appendCayleyProbes x u) (Fin.castLE (by omega) i))
      (cayleyRootedMarks hn (appendCayleyProbes x u) (Fin.castLE (by omega) j)) =
    scaledCayleyDistance x.1 (cayleyRootedMarks hn x i) (cayleyRootedMarks hn x j)
  rw [cayleyRootedMarks_appendCast, cayleyRootedMarks_appendCast]

/-- Restricting the augmented Brownian input matrix recovers the retained matrix. -/
theorem restrictRootedInputMatrix_brownian (m : ℕ) {r : ℕ} (f : C(unitInterval, ℝ))
    (v : ℕ → unitInterval) (u : Fin r → unitInterval) :
    restrictRootedInputMatrix (m := m) (r := r)
      (brownianRootedInputMatrix (m + r) f (insertJointProbeTimes m u v)) =
      brownianRootedInputMatrix m f v := by
  funext i j
  change dist (codedMarks f (insertJointProbeTimes m u v) i.val)
      (codedMarks f (insertJointProbeTimes m u v) j.val) =
    dist (codedMarks f v i.val) (codedMarks f v j.val)
  rw [codedMarks_insertPrefix m _ _ _ i, codedMarks_insertPrefix m _ _ _ j]

section
variable {Ω : Type*} [MeasurableSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

/-- Augmenting any Brownian cut-rain source by independent coding times produces the longer
rooted input law without changing the original excursion, marks or rain. -/
theorem map_brownianRootedInputMatrix_insertJointProbeTimes_of_source
    (hP : IsBrownianCutRainSource P e v points ξ) (m r : ℕ) :
    ((P : Measure Ω).prod (Measure.pi fun _ : Fin r => (volume : Measure unitInterval))).map
      (fun z => show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
        brownianRootedInputMatrix (m + r) (e z.1) (insertJointProbeTimes m z.2 (v z.1))) =
    brownianMarkCoordinatesLaw.toMeasure.map
      (fun z => show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
        brownianRootedInputMatrix (m + r) z.1 z.2) := by
  let U := Measure.pi fun _ : Fin r => (volume : Measure unitInterval)
  let Z (ω : Ω) := (e ω, v ω)
  have hZ : Measurable Z := hP.measurable_excursion.prodMk hP.measurable_times
  let F (z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × (Fin r → unitInterval)) :=
    show Fin (m + r + 1) → Fin (m + r + 1) → ℝ from
      brownianRootedInputMatrix (m + r) z.1.1 (insertJointProbeTimes m z.2 z.1.2)
  have hF : Measurable F := (measurable_brownianRootedInputMatrix _).comp
    (measurable_fst.fst.prodMk ((measurable_insertJointProbeTimes m r).comp
      (measurable_snd.prodMk measurable_fst.snd)))
  change ((P : Measure Ω).prod U).map (F ∘ Prod.map Z id) = _
  rw [← Measure.map_map hF (hZ.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hZ measurable_id, Measure.map_id,
    hP.independent_excursion_times.map_prod_eq_prod_map_map
      hP.measurable_excursion.aemeasurable hP.measurable_times.aemeasurable,
    hP.excursion_law, hP.time_law]
  exact map_brownianRootedInputMatrix_insertJointProbeTimes m r

end

end

end BGW.Fragmentation.BrownianCutDistanceLaw
