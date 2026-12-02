/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLimit
import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
import BGW.Fragmentation.BrownianCutDistanceLawAuxSourceLaw
import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawMoments

/-!
# Transfer from truncated component masses to actual cuts
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open BGW.ContinuumTrees BGW.ContinuumTrees.RealTree BGW.MetricMeasure BGW.Probability
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

private theorem clock_restriction_preserving {n : ℕ} (hn : 0 < n) (tree : LabelledTree n) :
    MeasurePreserving
      (fun τ : CayleyClockLabel n → ℝ => fun f : tree.1.edgeSet => τ (.inl f.val))
      (cayleyClockSourceLaw n (1 / Real.sqrt n)) (cayleyClockLaw tree) := by
  classical
  let lam := 1 / Real.sqrt n
  let ρ := expMeasure lam
  have hpos : 0 < lam := by positivity
  let _ : IsProbabilityMeasure ρ := isProbabilityMeasure_expMeasure hpos
  let f : tree.1.edgeSet ↪ CayleyClockLabel n :=
    ⟨fun e => .inl e.val, fun _ _ h => Subtype.ext (Sum.inl.inj h)⟩
  let F : (CayleyClockLabel n → ℝ) → (tree.1.edgeSet → ℝ) := fun τ e => τ (f e)
  have hF : Measurable F := Measurable.of_eval fun e => measurable_pi_apply (f e)
  refine ⟨hF, ?_⟩
  change (Measure.pi (fun _ : CayleyClockLabel n => ρ)).map F =
    Measure.pi (fun _ : tree.1.edgeSet => expMeasure (Real.sqrt n)⁻¹)
  rw [← one_div (Real.sqrt n)]
  change _ = Measure.pi (fun _ : tree.1.edgeSet => ρ)
  symm
  apply Measure.pi_eq
  intro s hs
  let R (l : CayleyClockLabel n) := if h : l ∈ Set.range f then s (f.invOfMemRange ⟨l, h⟩) else univ
  have hR (e : tree.1.edgeSet) : R (f e) = s e := by
    unfold R
    rw [dite_eq_left (Set.mem_range_self e)]
    congr 1
    exact f.right_inv_of_invOfMemRange e
  have hE : F ⁻¹' (univ.pi s) = (Finset.univ.map f : Set (CayleyClockLabel n)).pi R := by
    ext τ
    rw [mem_preimage, mem_univ_pi, Set.mem_pi]
    constructor
    · intro h l hl
      obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp hl
      rw [hR]
      exact h e
    · intro h e
      rw [← hR e]
      exact h (f e) (Finset.mem_map.mpr ⟨e, Finset.mem_univ _, rfl⟩)
  rw [Measure.map_apply hF (MeasurableSet.univ_pi hs), hE, Measure.pi_pi_finset,
    Finset.prod_map]
  simp only [hR]

private def actualErrorBound (n : ℕ) (T : ℝ≥0) : ℝ :=
  32 * (T : ℝ) / Real.sqrt n + 8 * ((T : ℝ) / n) ^ 2

private theorem fixed_cut_entry_tail {n k : ℕ}
    (hn : 0 < n) (tree : LabelledTree n) (marks : Fin k → Fin n) (T : ℝ≥0)
    (i j : Fin (k + 2)) {ε : ℝ} (hε : 0 < ε) :
    cayleyClockSourceLaw n (1 / Real.sqrt n)
      {τ | ε < |cayleyActualCutMatrix tree (fun f => τ (.inl f.val))
          (cayleyRootedMarks hn (tree, marks, τ)) T i j -
        cayleyTruncatedCutMatrix tree (fun f => τ (.inl f.val))
          (cayleyRootedMarks hn (tree, marks, τ)) T i j|} ≤
      ENNReal.ofReal (actualErrorBound n T / ε ^ 2) := by
  let a := cayleyRootedMarks hn (tree, marks, fun _ => 0)
  let F := fun τ : CayleyClockLabel n → ℝ => fun f : tree.1.edgeSet => τ (.inl f.val)
  let A (τ : tree.1.edgeSet → ℝ) :=
    cayleyActualCutMatrix tree τ a T i j - cayleyTruncatedCutMatrix tree τ a T i j
  let B := {τ | ε ^ 2 ≤ A τ ^ 2}
  let _ := isProbabilityMeasure_cayleyClockLaw tree
  have hmarkov := integral_sq_cayleyActualCutMatrix_sub_truncated_le tree a T i j
  have hreal : (cayleyClockLaw tree).real B ≤ actualErrorBound n T / ε ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr
    rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      hmarkov.1 _).trans hmarkov.2
  have hB : NullMeasurableSet B (cayleyClockLaw tree) :=
    hmarkov.1.aemeasurable.nullMeasurable measurableSet_Ici
  have hF := clock_restriction_preserving hn tree
  calc
    _ ≤ cayleyClockSourceLaw n (1 / Real.sqrt n) (F ⁻¹' B) := by
      apply measure_mono
      intro τ hτ
      change ε < |A (F τ)| at hτ
      change ε ^ 2 ≤ A (F τ) ^ 2
      nlinarith only [sq_abs (A (F τ)), hε, hτ]
    _ = cayleyClockLaw tree B := hF.measure_preimage hB
    _ ≤ _ := by
      simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
        ENNReal.ofReal_le_ofReal hreal

private theorem mixed_cut_entry_tail {n k : ℕ} (hn : 0 < n) (T : ℝ≥0)
    (i j : Fin (k + 2)) {ε : ℝ} (hε : 0 < ε) :
    (cayleyMarkedInputMeasure n k).real
      {x | ε < |cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
          (cayleyRootedMarks hn x) T i j -
        cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
          (cayleyRootedMarks hn x) T i j|} ≤ actualErrorBound n T / ε ^ 2 := by
  let _ := isProbabilityMeasure_uniformCayleyLaw hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ρ := Measure.uniformOfFinset (Finset.univ : Finset (Fin n))
  let _ : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self (by exact_mod_cast
      (Finset.card_ne_zero.mpr Finset.univ_nonempty)) (ENNReal.natCast_ne_top _)⟩
  let _ := isProbabilityMeasure_cayleyClockSourceLaw n (by positivity : 0 < 1 / Real.sqrt n)
  let A : Set (CayleyMarkedInput n k) :=
    {x | ε < |cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
        (cayleyRootedMarks hn x) T i j -
      cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
        (cayleyRootedMarks hn x) T i j|}
  have hA : MeasurableSet A := by
    apply measurableSet_lt measurable_const
    have ha := ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
      (measurable_cayleyActualCutMatrix hn k T)
    have ht := ((measurable_pi_apply j).comp (measurable_pi_apply i)).comp
      (measurable_cayleyTruncatedCutMatrix hn k T)
    exact (ha.sub ht).norm
  let K := ENNReal.ofReal (actualErrorBound n T / ε ^ 2)
  have hbound : cayleyMarkedInputMeasure n k A ≤ K := by
    change ((uniformCayleyLaw n).prod
      ((Measure.pi (fun _ : Fin k => ρ)).prod (cayleyClockSourceLaw n (1 / Real.sqrt n)))) A ≤ K
    rw [Measure.prod_apply hA]
    refine (lintegral_mono fun tree => ?_).trans_eq (by simp : (∫⁻ _, K
      ∂uniformCayleyLaw n) = K)
    rw [Measure.prod_apply (measurable_prodMk_left hA)]
    exact (lintegral_mono fun a => fixed_cut_entry_tail hn tree a T i j hε).trans_eq
      (by change (∫⁻ _, K ∂Measure.pi (fun _ : Fin k => ρ)) = K; simp)
  have hnonneg : 0 ≤ actualErrorBound n T / ε ^ 2 := by unfold actualErrorBound; positivity
  rw [measureReal_def, ← ENNReal.toReal_ofReal hnonneg]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

private theorem actual_cut_matrix_error {k : ℕ} (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputMeasure (n + 1) k).real {x |
        ε < dist (show Fin (k + 2) → Fin (k + 2) → ℝ from
          cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T)
          (cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
            (cayleyRootedMarks hn x) T)}) atTop (𝓝 0) := by
  let C := (Fintype.card (Fin (k + 2) × Fin (k + 2)) : ℝ)
  have hn : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hsmall : Tendsto (fun n : ℕ => C * (actualErrorBound (n + 1) T / ε ^ 2))
      atTop (𝓝 0) := by
    have h₁ := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hn)).const_mul
      (32 * (T : ℝ))
    have h₂ := (tendsto_inv_atTop_zero.comp hn).const_mul (T : ℝ)
    simpa [C, actualErrorBound, Function.comp_def, div_eq_mul_inv] using
      ((h₁.add ((h₂.pow 2).const_mul 8)).div_const (ε ^ 2)).const_mul C
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hsmall
  let hn := Nat.zero_lt_succ n
  let f (x : CayleyMarkedInput (n + 1) k) : Fin (k + 2) → Fin (k + 2) → ℝ :=
    cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T
  let g (x : CayleyMarkedInput (n + 1) k) : Fin (k + 2) → Fin (k + 2) → ℝ :=
    cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T
  let A (p : Fin (k + 2) × Fin (k + 2)) := {x | ε < |f x p.1 p.2 - g x p.1 p.2|}
  let μ := cayleyMarkedInputMeasure (n + 1) k
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_cayleyMarkedInputMeasure hn k
  have hA : {x | ε < dist (f x) (g x)} = ⋃ p, A p := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, A, Prod.exists]
    simp only [← not_le, dist_pi_le_iff hε.le, not_forall, Real.dist_eq]
  change μ.real _ ≤ _
  rw [hA]
  calc
    _ ≤ ∑ p, μ.real (A p) := measureReal_iUnion_fintype_le A
    _ ≤ ∑ _p : Fin (k + 2) × Fin (k + 2), actualErrorBound (n + 1) T / ε ^ 2 :=
      Finset.sum_le_sum fun p _ => mixed_cut_entry_tail hn T p.1 p.2 hε
    _ = _ := by simp [C, nsmul_eq_mul]

section

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

omit [StandardBorelSpace Ω] in
/-- The full normalized actual-count matrix at fixed horizon converges to the Brownian
truncated matrix by the bounded-horizon joint mass limit and the compensator estimate.
 -/
private theorem tendsto_cayleyActualCutMatrix_law_of_tendsto_cayleyTruncatedCutMatrix_joint
    (hjoint : ∀ (_ : IsBrownianCutRainSource P e v points ξ) (k p q : ℕ) (H : Fin q → ℝ≥0),
      Tendsto (fun n : ℕ =>
        let hn := Nat.zero_lt_succ n
        (cayleyMarkedInputLaw hn (k + p)).map
          (fun x => show CayleyBrownianJointOutput k p q from
          (cayleyRootedInputMatrix hn x, fun l =>
            cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
              (fun i => cayleyRootedMarks hn x (Fin.castLE (by omega) i)) (H l)))) atTop
        (𝓝 (P.map (fun ω =>
          (brownianRootedInputMatrix (k + p) (e ω) (v ω),
            fun l => brownianTruncatedCutMatrix k (H l) (e ω) (v ω) (points ω))))))
    (hmeas : ∀ (_ : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (T : ℝ≥0),
      AEMeasurable (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
        (P : Measure Ω))
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputLaw hn k).map (fun x =>
        cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T))
      atTop (𝓝 (P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)))) := by
  let μ := fun n : ℕ => cayleyMarkedInputLaw (Nat.zero_lt_succ n) k
  let E := Fin (k + 2) → Fin (k + 2) → ℝ
  let _ : MeasurableSpace E := inferInstanceAs (MeasurableSpace (Fin (k + 2) → Fin (k + 2) → ℝ))
  let _ : PseudoMetricSpace E :=
    inferInstanceAs (PseudoMetricSpace (Fin (k + 2) → Fin (k + 2) → ℝ))
  let _ : BorelSpace E := inferInstanceAs (BorelSpace (Fin (k + 2) → Fin (k + 2) → ℝ))
  let _ : SecondCountableTopology E :=
    inferInstanceAs (SecondCountableTopology (Fin (k + 2) → Fin (k + 2) → ℝ))
  let F (n : ℕ) (x : CayleyMarkedInput (n + 1) k) : E :=
    cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
      (cayleyRootedMarks (Nat.zero_lt_succ n) x) T
  let G (n : ℕ) (x : CayleyMarkedInput (n + 1) k) : E :=
    cayleyTruncatedCutMatrix x.1 (fun f => x.2.2 (.inl f.val))
      (cayleyRootedMarks (Nat.zero_lt_succ n) x) T
  let L (ω : Ω) : E := brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)
  let pr (z : CayleyBrownianJointOutput k 0 1) : E := z.2 0
  have htransfer := tendsto_probabilityMap_of_error_probability (E := E) μ (F := F) (G := G)
    (ν := P.map L)
    (fun n => measurable_cayleyActualCutMatrix (Nat.zero_lt_succ n) k T)
    (fun n => measurable_cayleyTruncatedCutMatrix (Nat.zero_lt_succ n) k T)
    (actual_cut_matrix_error T)
  refine htransfer ?_
  have hpr : Continuous pr := (continuous_apply 0).comp continuous_snd
  have h := (ProbabilityMeasure.continuous_map hpr).continuousAt.tendsto.comp
    (hjoint hP k 0 1 (fun _ => T))
  let f (n : ℕ) (x : CayleyMarkedInput (n + 1) k) : CayleyBrownianJointOutput k 0 1 :=
    (cayleyRootedInputMatrix (Nat.zero_lt_succ n) x, fun _ => G n x)
  let g (ω : Ω) : CayleyBrownianJointOutput k 0 1 :=
    (brownianRootedInputMatrix k (e ω) (v ω), fun _ => L ω)
  have hf (n : ℕ) : Measurable (f n) :=
    (measurable_cayleyRootedInputMatrix _ _).prodMk
      (Measurable.of_eval fun _ => measurable_cayleyTruncatedCutMatrix _ _ _)
  have hg : AEMeasurable g (P : Measure Ω) :=
    ((measurable_brownianRootedInputMatrix k).comp
      (hP.measurable_excursion.prodMk hP.measurable_times)).aemeasurable.prodMk
      (AEMeasurable.of_eval fun _ => hmeas hP k T)
  have hfin (n : ℕ) : ((μ n).map (f n)).map pr = (μ n).map (G n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact hpr.measurable.aemeasurable.map_map_of_aemeasurable (hf n).aemeasurable
  have hlim : (P.map g).map pr = P.map L := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact hpr.measurable.aemeasurable.map_map_of_aemeasurable hg
  have h' : Tendsto (fun n => ((μ n).map (f n)).map pr) atTop (𝓝 ((P.map g).map pr)) := by
    simpa only [Function.comp_def, Nat.add_zero, Fin.castLE_rfl, id_eq, μ, f, g, G, L] using h
  simpa only [hfin, hlim] using h'

/-- The full normalized actual-count matrix at fixed horizon converges to the Brownian
truncated matrix by the bounded-horizon joint mass limit and the compensator estimate.
 -/
theorem tendsto_cayleyActualCutMatrix_law
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputLaw hn k).map (fun x =>
        cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T))
      atTop (𝓝 (P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω)))) := by
  exact tendsto_cayleyActualCutMatrix_law_of_tendsto_cayleyTruncatedCutMatrix_joint
    tendsto_cayleyTruncatedCutMatrix_joint aemeasurable_brownianTruncatedCutMatrix hP k T

end

end

end BGW.Fragmentation
