/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.Basic
public import BGW.LocallyFinite.SurvivalBridges
public import Mathlib.Probability.ProductMeasure

/-!
# Many-to-one formulas for branching random walks

The one-generation displacement intensity records every active child coordinate. Recursive path
intensities prepend independent displacement steps. The fixed-generation many-to-one formulas
also provide normalized-walk and shared-shift first-moment identities.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace BGW.BranchingRandomWalk

open BGW.LocallyFinite

/-! ## ManyToOne interface: one-step and recursive path intensities -/

/-- The one-generation displacement intensity, summing only coordinates active in each
reproduction. The probability instance fixes the intended domain and makes every restricted
summand finite; infinite total mass is allowed. -/
@[nolint unusedArguments]
def intensity (L : Measure Reproduction) [IsProbabilityMeasure L] : Measure ℝ :=
  Measure.sum fun i : ℕ => (L.restrict {r | i < r.1}).map (fun r => r.2 i)

/-- The one-generation intensity is s-finite even when its total mass is infinite. -/
instance intensity_sFinite (L : Measure Reproduction) [IsProbabilityMeasure L] :
    SFinite (intensity L) := by
  unfold intensity
  infer_instance

/-- Integration against the one-generation intensity sums all active displacements. -/
theorem lintegral_intensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ y, g y ∂intensity L) = ∫⁻ r, ∑ i : Fin r.1, g (r.2 i) ∂L := by
  have hd (i : ℕ) : Measurable (fun r : Reproduction => r.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hA (i : ℕ) : MeasurableSet {r : Reproduction | i < r.1} :=
    (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage measurable_fst
  rw [intensity, lintegral_sum_measure]
  simp_rw [lintegral_map hg (hd _), ← lintegral_indicator (hA _)]
  rw [← lintegral_tsum]
  · apply lintegral_congr
    intro r
    have hpoint : (∑' i : ℕ, {r : Reproduction | i < r.1}.indicator
        (fun r => g (r.2 i)) r) = ∑ i : Fin r.1, g (r.2 i) := by
      rw [tsum_eq_sum (s := Finset.range r.1)]
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i _
        simp [Set.indicator, i.isLt]
      · intro b hb
        simp only [Finset.mem_range, not_lt] at hb
        simp [Set.indicator, Nat.not_lt.mpr hb]
    exact hpoint
  · intro i
    exact ((hg.comp (hd i)).indicator (hA i)).aemeasurable

/-- The total one-generation intensity is the existing extended offspring mean. -/
theorem intensity_univ (L : Measure Reproduction) [IsProbabilityMeasure L] :
    intensity L Set.univ = offspringMean (L.map Prod.fst) := by
  have h := lintegral_intensity L (g := fun _ => 1) measurable_const
  rw [offspringMean, lintegral_map (by fun_prop) measurable_fst]
  simpa using h

/-- One-generation intensity is invariant under changes to junk-coordinate laws. -/
theorem intensity_congr {L K : Measure Reproduction}
    [IsProbabilityMeasure L] [IsProbabilityMeasure K]
    (h : L.map restrictActive = K.map restrictActive) : intensity L = intensity K := by
  unfold intensity
  congr 1
  funext i
  have hd : Measurable (fun r : Reproduction => r.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hA : MeasurableSet {r : Reproduction | i < r.1} :=
    (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage measurable_fst
  have hcomp (M : Measure Reproduction) :
      ((M.restrict {r | i < r.1}).map restrictActive).map
          (fun r : Reproduction => r.2 i) =
        (M.restrict {r | i < r.1}).map (fun r => r.2 i) := by
    rw [Measure.map_map hd measurable_restrictActive]
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem hA] with r hr
    exact restrictActive_displacement r i |>.trans (ite_eq_left hr)
  have hrestrict (M : Measure Reproduction) :
      (M.restrict {r | i < r.1}).map restrictActive =
        (M.map restrictActive).restrict {r | i < r.1} := by
    exact Measure.restrict_map measurable_restrictActive hA |>.symm
  calc
    (L.restrict {r | i < r.1}).map (fun r => r.2 i) =
        ((L.restrict {r | i < r.1}).map restrictActive).map
          (fun r : Reproduction => r.2 i) := (hcomp L).symm
    _ = ((L.map restrictActive).restrict {r | i < r.1}).map
          (fun r : Reproduction => r.2 i) := by rw [hrestrict]
    _ = ((K.map restrictActive).restrict {r | i < r.1}).map
          (fun r : Reproduction => r.2 i) := by rw [h]
    _ = ((K.restrict {r | i < r.1}).map restrictActive).map
          (fun r : Reproduction => r.2 i) := by rw [hrestrict]
    _ = (K.restrict {r | i < r.1}).map (fun r => r.2 i) := hcomp K

/-- Recursive path intensity: Dirac mass on the empty path at zero, then prepend an independent
step using the s-finite binary product. -/
def pathIntensity (L : Measure Reproduction) [IsProbabilityMeasure L] :
    (n : ℕ) → Measure (Fin n → ℝ)
  | 0 => Measure.dirac Fin.elim0
  | n + 1 => ((intensity L).prod (pathIntensity L n)).map (fun p => Fin.cons p.1 p.2)

/-- Every recursive path intensity is s-finite, including for infinite offspring mean. -/
instance pathIntensity_sFinite (L : Measure Reproduction) [IsProbabilityMeasure L] (n : ℕ) :
    SFinite (pathIntensity L n) := by
  induction n with
  | zero => unfold pathIntensity; infer_instance
  | succ n ih =>
    unfold pathIntensity
    infer_instance

/-- The empty path intensity is Dirac mass at the unique empty vector. -/
@[simp]
theorem pathIntensity_zero (L : Measure Reproduction) [IsProbabilityMeasure L] :
    pathIntensity L 0 = Measure.dirac Fin.elim0 := by
  rfl

/-- The successor path intensity prepends a one-generation displacement by `Fin.cons`. -/
@[simp]
theorem pathIntensity_succ (L : Measure Reproduction) [IsProbabilityMeasure L] (n : ℕ) :
    pathIntensity L (n + 1) =
      ((intensity L).prod (pathIntensity L n)).map (fun p => Fin.cons p.1 p.2) := by
  rfl

/-- The unnormalized mass of generation `n` is the `n`th power of the total intensity. -/
theorem pathIntensity_univ (L : Measure Reproduction) [IsProbabilityMeasure L] (n : ℕ) :
    pathIntensity L n Set.univ = (intensity L Set.univ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pathIntensity_succ, Measure.map_apply (by fun_prop) MeasurableSet.univ,
      Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]
    ac_rfl

/-- Recursive path intensities depend only on the one-generation intensity. Junk invariance
then follows from `intensity_congr`. -/
theorem pathIntensity_congr {L K : Measure Reproduction}
    [IsProbabilityMeasure L] [IsProbabilityMeasure K]
    (h : intensity L = intensity K) (n : ℕ) : pathIntensity L n = pathIntensity K n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pathIntensity_succ, h, ih]

/-- Totalize the generation-length cast before selecting generation members. -/
private def incrementsOfLength (ω : ReproductionField) (n : ℕ) (u : Address) : Fin n → ℝ :=
  if h : u.length = n then fun i => increments ω u (Fin.cast h.symm i) else 0

private theorem incrementsOfLength_eq (ω : ReproductionField) {n : ℕ} {u : Address}
    (hu : u ∈ generation (tree ω) n) :
    incrementsOfLength ω n u = incrementsOfMem ω hu := by
  have hn := ((mem_generation (tree ω) n u).mp hu).2
  simp only [incrementsOfLength, dite_eq_left hn]
  funext i
  rfl

private theorem measurable_incrementsOfLength (n : ℕ) (u : Address) :
    Measurable (fun ω : ReproductionField => incrementsOfLength ω n u) := by
  classical
  by_cases hu : u.length = n
  · simp only [incrementsOfLength, dite_eq_left hu]
    exact measurable_pi_iff.mpr fun i => measurable_increments u (Fin.cast hu.symm i)
  · simp only [incrementsOfLength, dite_eq_right hu]
    exact measurable_const

private def generationSum (ω : ReproductionField) (n : ℕ) (F : (Fin n → ℝ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  (generation (tree ω) n).attach.sum fun u => F (incrementsOfMem ω u.property)

private theorem generationSum_eq_sum (ω : ReproductionField) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ≥0∞) :
    generationSum ω n F = ∑ u ∈ generation (tree ω) n, F (incrementsOfLength ω n u) := by
  rw [generationSum]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro u _
  exact congrArg F (incrementsOfLength_eq ω u.property).symm

private theorem measurable_generationSum (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) : Measurable (fun ω : ReproductionField => generationSum ω n F) := by
  classical
  have hm : Measurable (fun ω : ReproductionField => ∑' u : Address,
      (↑(generation (tree ω) n) : Set Address).indicator
        (fun u => F (incrementsOfLength ω n u)) u) := by
    apply Measurable.tsum
    intro u
    have hset : MeasurableSet {ω : ReproductionField | u ∈ generation (tree ω) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
    exact (hF.comp (measurable_incrementsOfLength n u)).indicator hset
  have heq : (fun ω : ReproductionField => generationSum ω n F) = fun ω =>
      ∑' u : Address, (↑(generation (tree ω) n) : Set Address).indicator
        (fun u => F (incrementsOfLength ω n u)) u := by
    funext ω
    rw [generationSum_eq_sum, sum_eq_tsum_indicator]
  rw [heq]
  exact hm

private theorem incrementsOfLength_cons (ω : ReproductionField) (n : ℕ) (j : ℕ)
    (u : Address) (hu : u.length = n) : incrementsOfLength ω (n + 1) (j :: u) =
      Fin.cons ((ω []).2 (j - 1)) (incrementsOfLength (subfield ω j) n u) := by
  classical
  have h : (j :: u).length = n + 1 := by simpa using hu
  simp only [incrementsOfLength, dite_eq_left h, dite_eq_left hu]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [increments_cons]
  · simp [increments_cons]

private theorem generationSum_succ (ω : ReproductionField) (n : ℕ)
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) :
    generationSum ω (n + 1) F = ∑ j : Fin (ω []).1,
      generationSum (subfield ω (j.val + 1)) n
        (fun z => F (Fin.cons ((ω []).2 j) z)) := by
  classical
  let A : ℕ → ℝ≥0∞ := fun j => generationSum (subfield ω (j + 1)) n
    (fun z => F (Fin.cons ((ω []).2 j) z))
  refine (show generationSum ω (n + 1) F = ∑ j ∈ Finset.range (ω []).1, A j from ?_) |>.trans
    (Fin.sum_univ_eq_sum_range A (ω []).1).symm
  dsimp [A]
  conv_lhs => rw [generationSum_eq_sum]
  conv_rhs =>
    enter [2, j]
    rw [generationSum_eq_sum]
  rw [generation, degree_tree, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_image]
    · have hj' : 1 ≤ j + 1 ∧ j + 1 ≤ (ω []).1 := by
        simp only [Finset.mem_range] at hj
        omega
      rw [child_tree_eq ω hj']
      apply Finset.sum_congr rfl
      intro v hv
      have hlen := ((mem_generation (tree (subfield ω (j + 1))) n v).mp hv).2
      rw [incrementsOfLength_cons ω n (j + 1) v hlen]
      simp
    · exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)

private theorem lintegral_eq_tsum_preimage_nat {α : Type*} [MeasurableSpace α]
    (M : Measure α) (c : α → ℕ) (hc : Measurable c) (g : α → ℝ≥0∞) :
    (∫⁻ a, g a ∂M) = ∑' k : ℕ, ∫⁻ a in c ⁻¹' {k}, g a ∂M := by
  have hu : ⋃ k : ℕ, c ⁻¹' {k} = Set.univ := by ext a; simp
  have h := lintegral_iUnion (μ := M) (s := fun k : ℕ => c ⁻¹' {k})
    (fun k => (MeasurableSet.of_discrete (s := {k})).preimage hc)
    (fun i j hij => Set.disjoint_left.mpr fun a hi hj => hij (hi.symm.trans hj)) g
  simpa only [hu, Measure.restrict_univ] using h

private theorem measurable_generationSum_cons {δ : Type*} [MeasurableSpace δ]
    (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F)
    {r : δ → ℝ} (hr : Measurable r) {f : δ → ReproductionField} (hf : Measurable f) :
    Measurable (fun p => generationSum (f p) n fun z => F (Fin.cons (r p) z)) := by
  classical
  have hc : Measurable (fun q : ℝ × (Fin n → ℝ) =>
      (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact Fin.cases (by simpa using measurable_fst)
      (fun j => by simpa only [Function.comp_def, Fin.cons_succ] using
        (measurable_pi_apply j).comp measurable_snd) i
  have hm : Measurable (fun p => ∑' u : Address,
      (↑(generation (tree (f p)) n) : Set Address).indicator (fun u =>
        F (Fin.cons (r p) (incrementsOfLength (f p) n u))) u) := by
    apply Measurable.tsum
    intro u
    have hset : MeasurableSet {p | u ∈ generation (tree (f p)) n} :=
      (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp (measurable_tree.comp hf))
    have hterm : Measurable (fun p =>
        F (Fin.cons (r p) (incrementsOfLength (f p) n u))) :=
      hF.comp (hc.comp (hr.prodMk ((measurable_incrementsOfLength n u).comp hf)))
    exact hterm.indicator hset
  have heq : (fun p => generationSum (f p) n fun z => F (Fin.cons (r p) z)) = fun p =>
      ∑' u : Address, (↑(generation (tree (f p)) n) : Set Address).indicator (fun u =>
        F (Fin.cons (r p) (incrementsOfLength (f p) n u))) u := by
    funext p
    rw [generationSum_eq_sum, sum_eq_tsum_indicator]
  rw [heq]
  exact hm

private theorem lintegral_children (L : Measure Reproduction) [IsProbabilityMeasure L]
    (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (ih : ∀ {G : (Fin n → ℝ) → ℝ≥0∞}, Measurable G →
      (∫⁻ ω, generationSum ω n G ∂fieldLaw L) = ∫⁻ z, G z ∂pathIntensity L n)
    (k : ℕ) (r : Reproduction) :
    (∫⁻ fs : Fin k → ReproductionField, ∑ i : Fin k,
      generationSum (fs i) n (fun z => F (Fin.cons (r.2 i) z))
        ∂Measure.pi (fun _ : Fin k => fieldLaw L)) =
      ∑ i : Fin k, ∫⁻ z, F (Fin.cons (r.2 i) z) ∂pathIntensity L n := by
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    have hc : Measurable (fun q : ℝ × (Fin n → ℝ) =>
      (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ)) := by
      apply measurable_pi_iff.mpr
      intro j
      exact Fin.cases (by simpa using measurable_fst)
        (fun l => by simpa only [Function.comp_def, Fin.cons_succ] using
          (measurable_pi_apply l).comp measurable_snd) j
    have hG : Measurable (fun z => F (Fin.cons (r.2 i) z)) :=
      hF.comp (hc.comp (measurable_const.prodMk measurable_id))
    rw [(measurePreserving_eval (fun _ : Fin k => fieldLaw L) i).lintegral_comp
      (measurable_generationSum n hG), ih hG]
  · intro i _
    have hc : Measurable (fun q : ℝ × (Fin n → ℝ) =>
      (Fin.cons q.1 q.2 : Fin (n + 1) → ℝ)) := by
      apply measurable_pi_iff.mpr
      intro j
      exact Fin.cases (by simpa using measurable_fst)
        (fun l => by simpa only [Function.comp_def, Fin.cons_succ] using
          (measurable_pi_apply l).comp measurable_snd) j
    exact measurable_generationSum n
      (hF.comp (hc.comp (measurable_const.prodMk measurable_id))) |>.comp (measurable_pi_apply i)

private theorem lintegral_generationSum_succ_root (L : Measure Reproduction)
    [IsProbabilityMeasure L] (n : ℕ) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞}
    (hF : Measurable F)
    (ih : ∀ {G : (Fin n → ℝ) → ℝ≥0∞}, Measurable G →
      (∫⁻ ω, generationSum ω n G ∂fieldLaw L) = ∫⁻ z, G z ∂pathIntensity L n)
    (k : ℕ) :
    (∫⁻ ω in {ω | (ω []).1 = k}, generationSum ω (n + 1) F ∂fieldLaw L) =
      ∫⁻ r in {r : Reproduction | r.1 = k}, ∑ i : Fin r.1,
        (∫⁻ z, F (Fin.cons (r.2 i) z) ∂pathIntensity L n) ∂L := by
  let G : ReproductionField → Reproduction × (Fin k → ReproductionField) :=
    fun ω => (ω [], fun i : Fin k => subfield ω (i.val + 1))
  let H : Reproduction × (Fin k → ReproductionField) → ℝ≥0∞ := fun p => ∑ i : Fin k,
    generationSum (p.2 i) n (fun z => F (Fin.cons (p.1.2 i) z))
  have hG : Measurable G := (measurable_pi_apply []).prodMk
    (Measurable.of_eval fun i => measurable_subfield (i.val + 1))
  have hH : Measurable H := by
    apply Finset.measurable_sum
    intro i _
    exact measurable_generationSum_cons n hF
      ((measurable_pi_apply i.val).comp (measurable_snd.comp measurable_fst))
      (measurable_pi_apply i |>.comp measurable_snd)
  have hset : MeasurableSet {ω : ReproductionField | (ω []).1 = k} :=
    (MeasurableSet.of_discrete (s := {k})).preimage (measurable_fst.comp (measurable_pi_apply []))
  calc
    _ = ∫⁻ ω in {ω | (ω []).1 = k}, H (G ω) ∂fieldLaw L := by
      apply setLIntegral_congr_fun hset
      intro ω hω
      dsimp [H, G]
      change (ω []).1 = k at hω
      cases hω
      exact generationSum_succ ω n F
    _ = ∫⁻ p, H p ∂((fieldLaw L).restrict {ω | (ω []).1 = k}).map G :=
      (lintegral_map hH hG).symm
    _ = ∫⁻ p, H p ∂(L.restrict {r : Reproduction | r.1 = k}).prod
        (Measure.pi fun _ : Fin k => fieldLaw L) := by rw [fieldLaw_restrict_root]
    _ = ∫⁻ r, (∫⁻ fs, H (r, fs) ∂Measure.pi fun _ : Fin k => fieldLaw L)
        ∂L.restrict {r : Reproduction | r.1 = k} := lintegral_prod _ hH.aemeasurable
    _ = ∫⁻ r in {r : Reproduction | r.1 = k}, ∑ i : Fin k,
        (∫⁻ z, F (Fin.cons (r.2 i) z) ∂pathIntensity L n) ∂L := by
      apply lintegral_congr
      intro r
      exact lintegral_children L n hF ih k r
    _ = _ := by
      apply setLIntegral_congr_fun
      · exact (MeasurableSet.of_discrete (s := {k})).preimage measurable_fst
      · intro r hr
        change r.1 = k at hr
        cases hr
        rfl

private theorem lintegral_path_exp (L : Measure Reproduction) [IsProbabilityMeasure L]
    (n : ℕ) (x θ : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (θ * (x + ∑ i : Fin n, y i))) ∂pathIntensity L n) =
      ENNReal.ofReal (Real.exp (θ * x)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂intensity L) ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pathIntensity_succ, lintegral_map (by fun_prop) (by fun_prop),
      lintegral_prod _ (by fun_prop)]
    have hpoint (y : ℝ) (z : Fin n → ℝ) :
        θ * (x + ∑ i, Fin.cons y z i) = θ * ((x + y) + ∑ i, z i) := by
      rw [Fin.sum_cons]
      ring
    simp_rw [hpoint]
    simp_rw [ih]
    simp_rw [show ∀ y : ℝ, θ * (x + y) = θ * x + θ * y by intro y; ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rw [show (fun y : ℝ => (ENNReal.ofReal (Real.exp (θ * x)) *
        ENNReal.ofReal (Real.exp (θ * y))) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂intensity L) ^ n) =
      fun y : ℝ => (ENNReal.ofReal (Real.exp (θ * x)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂intensity L) ^ n) *
          ENNReal.ofReal (Real.exp (θ * y)) by funext y; ac_rfl]
    rw [lintegral_const_mul _ (by fun_prop), pow_succ]
    ac_rfl

/-- Active-coordinate sums are measurable for every nonnegative measurable observable. -/
theorem measurable_activeSum {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun r : Reproduction => ∑ i : Fin r.1, g (r.2 i)) := by
  have hd (i : ℕ) : Measurable (fun r : Reproduction => r.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have hA (i : ℕ) : MeasurableSet {r : Reproduction | i < r.1} :=
    (MeasurableSet.of_discrete (s := {k : ℕ | i < k})).preimage measurable_fst
  have hm : Measurable (fun r : Reproduction => ∑' i : ℕ,
      {r : Reproduction | i < r.1}.indicator (fun r => g (r.2 i)) r) :=
    Measurable.tsum fun i => ((hg.comp (hd i)).indicator (hA i))
  have heq : (fun r : Reproduction => ∑ i : Fin r.1, g (r.2 i)) = fun r => ∑' i : ℕ,
      {r : Reproduction | i < r.1}.indicator (fun r => g (r.2 i)) r := by
    funext r
    rw [tsum_eq_sum (s := Finset.range r.1)]
    · rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator, i.isLt]
    · intro b hb
      simp only [Finset.mem_range, not_lt] at hb
      simp [Set.indicator, Nat.not_lt.mpr hb]
  rw [heq]
  exact hm

private theorem pi_eq_map_cons {ν : Measure ℝ} [IsProbabilityMeasure ν] (n : ℕ) :
    Measure.pi (fun _ : Fin (n + 1) => ν) =
      (ν.prod (Measure.pi fun _ : Fin n => ν)).map (fun p => Fin.cons p.1 p.2) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm.map_eq
  simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using h.symm
/-- **Many-to-one at a fixed generation:** the field expectation of any nonnegative measurable
active-path observable is its integral against recursive path intensity. No moment assumption or
independence between siblings is required; the attached generation supplies the length cast. -/
theorem lintegral_sum_generation (L : Measure Reproduction) [IsProbabilityMeasure L]
    (n : ℕ) {F : (Fin n → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ ω, (generation (tree ω) n).attach.sum
        (fun u => F (incrementsOfMem ω u.property)) ∂fieldLaw L) =
      ∫⁻ y, F y ∂pathIntensity L n := by
  induction n with
  | zero =>
    change (∫⁻ ω, generationSum ω 0 F ∂fieldLaw L) = _
    have hpoint (ω : ReproductionField) : generationSum ω 0 F = F Fin.elim0 := by
      unfold generationSum
      have hv (u : {v // v ∈ generation (tree ω) 0}) :
          incrementsOfMem ω u.property = Fin.elim0 := Subsingleton.elim _ _
      simp only [hv]
      simp [BGW.LocallyFinite.generation.eq_1]
    simp [hpoint]
  | succ n ih =>
    let H : ℝ → ℝ≥0∞ := fun y => ∫⁻ z, F (Fin.cons y z) ∂pathIntensity L n
    have hH : Measurable H := by
      exact (show Measurable (Function.uncurry fun y z => F (Fin.cons y z)) by
        fun_prop).lintegral_prod_right
    change (∫⁻ ω, generationSum ω (n + 1) F ∂fieldLaw L) = _
    rw [lintegral_eq_tsum_preimage_nat (fieldLaw L) (fun ω => (ω []).1)
      (measurable_fst.comp (measurable_pi_apply []))]
    change (∑' k : ℕ, ∫⁻ ω in {ω | (ω []).1 = k},
      generationSum ω (n + 1) F ∂fieldLaw L) = _
    simp_rw [lintegral_generationSum_succ_root L n hF (fun hG => ih hG)]
    change (∑' k : ℕ, ∫⁻ r in (fun r : Reproduction => r.1) ⁻¹' {k},
      ∑ i : Fin r.1, H (r.2 i) ∂L) = _
    rw [← lintegral_eq_tsum_preimage_nat L (fun r => r.1) measurable_fst,
      ← lintegral_intensity L hH, pathIntensity_succ,
      lintegral_map hF (by fun_prop), lintegral_prod _ (by fun_prop)]

/-- Positional many-to-one: a position is the initial point plus the sum of its path increments.
-/
theorem lintegral_sum_generation_position (L : Measure Reproduction)
    [IsProbabilityMeasure L] (n : ℕ) (x : ℝ) {G : ℝ → ℝ≥0∞} (hG : Measurable G) :
    (∫⁻ ω, (generation (tree ω) n).attach.sum
        (fun u => G (position x ω u.val)) ∂fieldLaw L) =
      ∫⁻ y, G (x + ∑ i : Fin n, y i) ∂pathIntensity L n := by
  let F : (Fin n → ℝ) → ℝ≥0∞ := fun y => G (x + ∑ i : Fin n, y i)
  have hF : Measurable F := by fun_prop
  rw [← lintegral_sum_generation L n hF]
  apply lintegral_congr
  intro ω
  apply Finset.sum_congr rfl
  intro u _
  rw [position_eq_add_sum_increments]
  apply congrArg G
  apply congrArg (x + ·)
  exact (Fin.sum_congr' (increments ω u.val)
    ((mem_generation (tree ω) n u.val).mp u.property).2.symm).symm

/-- The exponential generation sum has mean `exp (θ * x)` times the `n`th power of the
one-generation exponential intensity, with no finite-mean restriction. -/
theorem lintegral_sum_generation_exp (L : Measure Reproduction)
    [IsProbabilityMeasure L] (n : ℕ) (x θ : ℝ) :
    (∫⁻ ω, (generation (tree ω) n).attach.sum (fun u =>
        ENNReal.ofReal (Real.exp (θ * position x ω u.val))) ∂fieldLaw L) =
      ENNReal.ofReal (Real.exp (θ * x)) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (θ * y)) ∂intensity L) ^ n := by
  have hG : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (θ * y))) := by fun_prop
  rw [lintegral_sum_generation_position L n x hG]
  exact lintegral_path_exp L n x θ

/-! ## Normalized walk and shared-shift reproduction -/

/-- Raw inverse-mass normalization of the one-generation intensity. It is a probability law only
under the explicitly guarded positive finite-mass hypotheses below, and is zero when the total
intensity is zero or infinite. -/
def normalizedIntensity (L : Measure Reproduction) [IsProbabilityMeasure L] : Measure ℝ :=
  (intensity L Set.univ)⁻¹ • intensity L

/-- Positive finite total intensity makes `normalizedIntensity` a probability measure. -/
theorem isProbabilityMeasure_normalizedIntensity (L : Measure Reproduction) [IsProbabilityMeasure L]
    (hm0 : 0 < (intensity L Set.univ)) (hmfin : (intensity L Set.univ) ≠ ⊤) :
    IsProbabilityMeasure (normalizedIntensity L) := by
  refine ⟨?_⟩
  change (intensity L Set.univ)⁻¹ * intensity L Set.univ = 1
  exact ENNReal.inv_mul_cancel hm0.ne' hmfin

/-- Under positive finite total intensity, recursive path intensity is `m^n` times the law of `n`
independent normalized steps. This deliberately does not use the unguarded raw definition. -/
theorem pathIntensity_eq_smul_pi (L : Measure Reproduction) [IsProbabilityMeasure L]
    (hm0 : 0 < (intensity L Set.univ)) (hmfin : (intensity L Set.univ) ≠ ⊤) (n : ℕ) :
    pathIntensity L n = (intensity L Set.univ) ^ n •
      Measure.pi (fun _ : Fin n => normalizedIntensity L) := by
  let _ := isProbabilityMeasure_normalizedIntensity L hm0 hmfin
  have hI : intensity L Set.univ • normalizedIntensity L = intensity L := by
    rw [normalizedIntensity, smul_smul, ENNReal.mul_inv_cancel hm0.ne' hmfin, one_smul]
  induction n with
  | zero =>
    simpa only [pathIntensity_zero, pow_zero, one_smul] using
      (Measure.pi_of_empty (fun _ : Fin 0 => normalizedIntensity L) Fin.elim0).symm
  | succ n ih =>
    calc
      pathIntensity L (n + 1) = ((intensity L).prod
          ((intensity L Set.univ) ^ n •
            Measure.pi (fun _ : Fin n => normalizedIntensity L))).map
          (fun p => Fin.cons p.1 p.2) := by rw [pathIntensity_succ, ih]
      _ = (((intensity L Set.univ • normalizedIntensity L).prod
          ((intensity L Set.univ) ^ n •
            Measure.pi (fun _ : Fin n => normalizedIntensity L))).map
          (fun p => Fin.cons p.1 p.2)) := by rw [hI]
      _ = ((intensity L Set.univ) • (intensity L Set.univ) ^ n) •
          ((normalizedIntensity L).prod
            (Measure.pi fun _ : Fin n => normalizedIntensity L)).map
            (fun p => Fin.cons p.1 p.2) := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right,
          Measure.map_smul _ (by fun_prop), Measure.map_smul _ (by fun_prop), smul_smul]
        congr 1
      _ = _ := by
        rw [← pi_eq_map_cons, pow_succ]
        congr 1
        ac_rfl

/-- Reproduction with count law `μ` and displacements `e - y i`, where `e` is shared by all
siblings and `y` is an iid sequence. Sibling dependence is therefore part of the library model.
All three probability hypotheses fix the intended domain; in particular, `infinitePi` is zero
outside its probability domain. -/
@[nolint unusedArguments]
def sharedShiftLaw (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    Measure Reproduction :=
  ((μ.prod η).prod (Measure.infinitePi fun _ : ℕ => ξ)).map
    (fun p => (p.1.1, fun i => p.1.2 - p.2 i))

/-- The arbitrary shared-shift construction is a probability measure. -/
instance sharedShiftLaw_probability (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    IsProbabilityMeasure (sharedShiftLaw μ η ξ) := by
  unfold sharedShiftLaw
  infer_instance

/-- The shared-shift intensity is the offspring mean times the law of one shared-shift
displacement. The exponential specialization of [Kortchemski2013] does not require a separate
library
construction. -/
theorem intensity_sharedShiftLaw (μ : Measure ℕ) (η ξ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] [IsProbabilityMeasure ξ] :
    intensity (sharedShiftLaw μ η ξ) =
      offspringMean μ • (η.prod ξ).map (fun p => p.1 - p.2) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_intensity _ hg, lintegral_smul_measure]
  let D : ℝ≥0∞ := ∫⁻ y, g y ∂(η.prod ξ).map (fun p => p.1 - p.2)
  have hD : D = ∫⁻ e, ∫⁻ z, g (e - z) ∂ξ ∂η := by
    dsimp [D]
    rw [lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop)]
  have hsum (k : ℕ) (e : ℝ) :
      (∫⁻ y : ℕ → ℝ, ∑ i : Fin k, g (e - y i)
        ∂Measure.infinitePi (fun _ : ℕ => ξ)) = k * ∫⁻ z, g (e - z) ∂ξ := by
    rw [lintegral_finsetSum]
    · calc
        _ = ∑ _i : Fin k, ∫⁻ z, g (e - z) ∂ξ := by
          apply Finset.sum_congr rfl
          intro i _
          simpa only [Function.eval, Function.comp_def, id_eq, Pi.sub_apply] using
            (measurePreserving_eval_infinitePi (fun _ : ℕ => ξ) i.val).lintegral_comp
              (hg.comp (measurable_const.sub measurable_id))
        _ = _ := by simp
    · intro i _
      exact hg.comp (measurable_const.sub ((measurable_pi_apply i.val).comp measurable_id))
  have hactive : Measurable (fun r : Reproduction => ∑ i : Fin r.1, g (r.2 i)) :=
    measurable_activeSum hg
  have hmap : Measurable (fun a : (ℕ × ℝ) × (ℕ → ℝ) =>
      (a.1.1, fun i => a.1.2 - a.2 i)) := by fun_prop
  have hfull : Measurable (fun a : (ℕ × ℝ) × (ℕ → ℝ) =>
      ∑ i : Fin a.1.1, g (a.1.2 - a.2 i)) := hactive.comp hmap
  rw [sharedShiftLaw, lintegral_map hactive hmap, lintegral_prod _ hfull.aemeasurable]
  simp_rw [hsum]
  have he : Measurable (fun e : ℝ => ∫⁻ z, g (e - z) ∂ξ) :=
    (show Measurable (Function.uncurry fun e z => g (e - z)) by
      fun_prop).lintegral_prod_right
  have hke : Measurable (fun x : ℕ × ℝ =>
      (x.1 : ℝ≥0∞) * ∫⁻ z, g (x.2 - z) ∂ξ) :=
    ((measurable_of_countable _).comp measurable_fst).mul (he.comp measurable_snd)
  rw [lintegral_prod _ hke.aemeasurable]
  simp_rw [lintegral_const_mul _ he]
  rw [← hD]
  change (∫⁻ x : ℕ, (x : ℝ≥0∞) * D ∂μ) = offspringMean μ * D
  rw [lintegral_mul_const D (measurable_of_countable _), offspringMean]

end BGW.BranchingRandomWalk
