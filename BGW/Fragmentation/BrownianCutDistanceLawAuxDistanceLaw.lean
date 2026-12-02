/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxAnnealed
public import BGW.Fragmentation.BrownianCutDistanceLawAuxLipschitz
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTailLaw
import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLawActual

/-!
# Brownian cut-distance laws from the fixed-horizon limit

The finite laws follow from the Cayley comparison and horizon exhaustion.
Finite square prefixes determine the full array law. Reindexing gives BM13's
sampled array, and a single rooted entry gives the Rayleigh height marginal.
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.ContinuumTrees BGW.ContinuumTrees.RealTree
open scoped ENNReal NNReal BoundedContinuousFunction BGW.Combinatorics.CayleyPairDistance

noncomputable section

section BrownianDistanceLaw

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {P : ProbabilityMeasure Ω} {e : Ω → C(unitInterval, ℝ)} {v : Ω → ℕ → unitInterval}
  {points : Ω → RainSlab → FiniteSlab} {ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)}

private abbrev ActualCutMatrixLimit (P : ProbabilityMeasure Ω) (e : Ω → C(unitInterval, ℝ))
    (v : Ω → ℕ → unitInterval) (points : Ω → RainSlab → FiniteSlab)
    (ξ : Ω → RainSlab → Measure (ℝ≥0 × ℝ)) : Prop :=
  ∀ (_hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) (T : ℝ≥0),
    Tendsto (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      (cayleyMarkedInputLaw hn k).map (fun x =>
        cayleyActualCutMatrix x.1 (fun f => x.2.2 (.inl f.val)) (cayleyRootedMarks hn x) T))
      atTop (𝓝 (P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))))

open scoped Matrix.Norms.Elementwise in
/-- The complete joint cut-distance matrix on `ρ,0,…,k` has the shifted iid ordinary
law of BM13 Lemma 5. The original root of [KortchemskiThevenin2023] stays in the cut
matrix as label zero.
 -/
private theorem brownianCutDistanceMatrix_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    HasLaw (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      ((brownianMarkCoordinatesLaw.map (fun z =>
        brownianShiftedInputMatrix (k + 1) z.1 z.2) : ProbabilityMeasure _) : Measure _)
      (P : Measure Ω) := by
  let full := fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω)
  let μ : ProbabilityMeasure (Fin (k + 2) → Fin (k + 2) → ℝ) := P.map full
  let ν : ProbabilityMeasure (Fin (k + 2) → Fin (k + 2) → ℝ) :=
    brownianMarkCoordinatesLaw.map (fun z => brownianShiftedInputMatrix (k + 1) z.1 z.2)
  have hfull := aemeasurable_brownianCutDistanceMatrix hP k
  refine ⟨hfull, ?_⟩
  suffices he : μ = ν from congrArg ProbabilityMeasure.toMeasure he
  apply tendsto_nhds_unique (tendsto_const_nhds (x := μ) (f := atTop (α := ℕ)))
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro g hg ⟨L, hL⟩
  let f : (Fin (k + 2) → Fin (k + 2) → ℝ) →ᵇ ℝ :=
    ⟨⟨g, hL.continuous⟩, hg⟩
  let fmat : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ →ᵇ ℝ := f
  let test (m : ProbabilityMeasure (Fin (k + 2) → Fin (k + 2) → ℝ)) :=
    ∫ D, f D ∂m.toMeasure
  let horizon (T : ℝ≥0) : ProbabilityMeasure (Fin (k + 2) → Fin (k + 2) → ℝ) :=
    P.map (fun ω => brownianTruncatedCutMatrix k T (e ω) (v ω) (points ω))
  have hiid := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_cayleyIIDInputMatrix_law (k + 1)) fmat
  have hcayley (T : ℝ≥0) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (hactual hP k T) fmat
  have hbrownian : Tendsto (fun T => test (horizon T)) atTop (𝓝 (test μ)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (tendsto_brownianTruncatedCutMatrix_law hP k) fmat
  have hlimsup (T : ℝ≥0) :
      limsup (fun n : ℕ =>
        let hn := Nat.zero_lt_succ n
        let cut := ∫ x, fmat (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val))
          (cayleyRootedMarks hn x) T) ∂cayleyMarkedInputMeasure (n + 1) k
        let fresh := ∫ x, fmat (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure (n + 1) (k + 2)
        |cut - fresh|) atTop = |test (horizon T) - test ν| := by
    apply Tendsto.limsup_eq
    refine (((hcayley T).sub hiid).abs).congr' (Eventually.of_forall fun n => ?_)
    simp only [ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_cayleyActualCutMatrix (Nat.zero_lt_succ n) k T).aemeasurable
        fmat.continuous.measurable.aestronglyMeasurable,
      integral_map (measurable_cayleyIIDInputMatrix (Nat.zero_lt_succ n) (k + 2)).aemeasurable
        fmat.continuous.measurable.aestronglyMeasurable]
    rfl
  have hzero := tendsto_limsup_cayleyActualCutMatrix_test_sub_iid k fmat
    (show LipschitzWith L fmat from hL)
  simp_rw [hlimsup] at hzero
  have heq : test μ = test ν :=
    sub_eq_zero.mp (abs_eq_zero.mp (tendsto_nhds_unique
      (hbrownian.sub (tendsto_const_nhds (x := test ν))).abs hzero))
  change Tendsto (fun _ : ℕ => test μ) atTop (𝓝 (test ν))
  rw [← heq]
  exact tendsto_const_nhds

/-- Annealed rerooting rewrites the ordinary side as the CRT root with `k+1` iid
mass marks. This gives the rooted matrix law used by the reconstruction of
[KortchemskiThevenin2023]. -/
private theorem brownianCutDistanceMatrix_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    HasLaw (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      ((brownianMarkCoordinatesLaw.map (fun z =>
        brownianRootedInputMatrix (k + 1) z.1 z.2) : ProbabilityMeasure _) : Measure _)
      (P : Measure Ω) := by
  rw [brownianRootedInputMatrix_law_eq_shifted]
  exact brownianCutDistanceMatrix_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law
    hactual hP k

private def squarePrefix (k : ℕ) (D : ℕ → ℕ → ℝ) :
    Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ :=
  fun i j => D i j

private theorem measurable_prefix (k : ℕ) : Measurable (squarePrefix k) :=
  Measurable.of_eval_matrix _ fun i j =>
    (measurable_pi_apply (j : ℕ)).comp (measurable_pi_apply (i : ℕ))

private theorem measure_eq_of_square_prefixes {μ ν : Measure (ℕ → ℕ → ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ k, μ.map (squarePrefix k) = ν.map (squarePrefix k)) : μ = ν := by
  let U := (MeasurableEquiv.curry ℕ ℕ ℝ).symm
  have hU : Measurable U := U.measurable
  apply U.measurableEmbedding.map_injective
  apply ext_of_generate_finite (measurableCylinders (fun _ : ℕ × ℕ => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders S).mp hS
    let k := I.sup (fun p => max p.1 p.2)
    let project (D : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ) (p : I) : ℝ :=
      have hp : max p.val.1 p.val.2 ≤ k := Finset.le_sup (f := fun q => max q.1 q.2) p.2
      D ⟨p.val.1, by omega⟩ ⟨p.val.2, by omega⟩
    have hproject : Measurable project := Measurable.of_eval fun _ => Matrix.measurable_apply
    have hpre : U ⁻¹' cylinder (α := fun _ : ℕ × ℕ => ℝ) I A =
        squarePrefix k ⁻¹' (project ⁻¹' A) := rfl
    rw [Measure.map_apply hU (hA.cylinder I),
      Measure.map_apply hU (hA.cylinder I), hpre,
      ← Measure.map_apply (measurable_prefix k) (hproject hA),
      ← Measure.map_apply (measurable_prefix k) (hproject hA), h k]
  · exact measure_univ.trans measure_univ.symm

omit [StandardBorelSpace Ω] in
private theorem hasLaw_of_square_prefixes {Ω' : Type*} [MeasurableSpace Ω']
    {Q : ProbabilityMeasure Ω'} {X : Ω → ℕ → ℕ → ℝ} {Y : Ω' → ℕ → ℕ → ℝ}
    (hY : Measurable Y)
    (h : ∀ k, HasLaw (squarePrefix k ∘ X)
      (Q.toMeasure.map (squarePrefix k ∘ Y)) P.toMeasure) :
    HasLaw X (Q.toMeasure.map Y) P.toMeasure := by
  have hX : AEMeasurable X P.toMeasure := by
    refine AEMeasurable.of_eval fun i => AEMeasurable.of_eval fun j => ?_
    let k := max i j
    let a : Fin (k + 2) := ⟨i, by omega⟩
    let b : Fin (k + 2) := ⟨j, by omega⟩
    exact (Matrix.measurable_apply (i := a) (j := b)).comp_aemeasurable (h k).aemeasurable
  refine ⟨hX, ?_⟩
  apply measure_eq_of_square_prefixes
  intro k
  rw [(measurable_prefix k).aemeasurable.map_map_of_aemeasurable hX,
    Measure.map_map (measurable_prefix k) hY]
  exact (h k).map_eq

private def cutLabel : ℕ → Option ℕ
  | 0 => none
  | i + 1 => some i

private theorem cutLabel_fin (k : ℕ) (i : Fin (k + 2)) :
    cutLabel i = Fin.cases none (fun j => some j.val) i := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

private theorem prefix_cut_array (k : ℕ) (e : C(unitInterval, ℝ)) (v : ℕ → unitInterval)
    (points : RainSlab → FiniteSlab) :
    squarePrefix k (fun i j => brownianCutDistanceArray e v points (cutLabel i) (cutLabel j)) =
      brownianCutDistanceMatrix k e v points := by
  funext i j
  simp only [squarePrefix, brownianCutDistanceMatrix, cutLabel_fin]

private theorem measurable_shifted_array :
    Measurable (fun (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) i j =>
      Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  let k := max i j
  let a : Fin (k + 2) := ⟨i, by omega⟩
  let b : Fin (k + 2) := ⟨j, by omega⟩
  have h : Measurable (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      brownianShiftedInputMatrix (k + 1) z.1 z.2 a b) :=
    (measurable_brownianShiftedInputMatrix (k + 1)).eval_matrix
  simpa only [brownianShiftedInputMatrix_apply] using h

private theorem measurable_rooted_array :
    Measurable (fun (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) i j =>
      dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j)) := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  let k := max i j
  let a : Fin (k + 2) := ⟨i, by omega⟩
  let b : Fin (k + 2) := ⟨j, by omega⟩
  exact (measurable_brownianRootedInputMatrix (k + 1)).eval_matrix (i := a) (j := b)

/-- Cylinder extension gives the infinite joint law for [KortchemskiThevenin2023], retaining the
original root as label zero on the cut side. The ordinary side indexes the iid marks from zero. -/
private theorem brownianCutDistanceArray_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some i
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j))) (P : Measure Ω) := by
  change HasLaw (fun ω i j =>
    brownianCutDistanceArray (e ω) (v ω) (points ω) (cutLabel i) (cutLabel j)) _ _
  apply hasLaw_of_square_prefixes measurable_shifted_array
  intro k
  have hshift :
      (squarePrefix k ∘ fun z i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j)) =
        (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
          brownianShiftedInputMatrix (k + 1) z.1 z.2) := by
    funext z i j
    exact (brownianShiftedInputMatrix_apply (k + 1) z.1 z.2 i j).symm
  rw [hshift]
  simpa only [Function.comp_def, prefix_cut_array, ProbabilityMeasure.toMeasure_map] using
    brownianCutDistanceMatrix_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law hactual hP k

/-- Cylinder extension gives the infinite rooted law, retaining both the extra cut root and
the original root of [KortchemskiThevenin2023]. The ordinary side uses the CRT root followed by the
iid mass marks. -/
private theorem brownianCutDistanceArray_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some i
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j))) (P : Measure Ω) := by
  change HasLaw (fun ω i j =>
    brownianCutDistanceArray (e ω) (v ω) (points ω) (cutLabel i) (cutLabel j)) _ _
  apply hasLaw_of_square_prefixes measurable_rooted_array
  intro k
  change HasLaw (squarePrefix k ∘ _) (brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
    brownianRootedInputMatrix (k + 1) z.1 z.2)) _
  simpa only [Function.comp_def, prefix_cut_array, ProbabilityMeasure.toMeasure_map] using
    brownianCutDistanceMatrix_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law hactual hP k

private def bm13Index : ℕ → ℕ
  | 0 => 0
  | i + 1 => i + 2

private theorem bm13Index_injective : Function.Injective bm13Index := by
  intro i j h
  cases i <;> cases j <;> simp [bm13Index] at h ⊢
  exact h

private theorem cutLabel_bm13Index (i : ℕ) :
    cutLabel (bm13Index i) = (match i with | 0 => none | j + 1 => some (j + 1)) := by
  cases i <;> rfl

/-- BM13 Lemma 5 with its literal iid cut targets. Drop the original-root label zero of
[KortchemskiThevenin2023] and retain
the extra cut root as BM13 index zero. On the ordinary side, index `i` is `ξ(i+1)`.
 -/
private theorem brownianSampledCutDistance_hasLaw_BM13_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ)
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some (i + 1)
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j))) (P : Measure Ω) := by
  let project (D : ℕ → ℕ → ℝ) (i j : ℕ) := D (bm13Index i) (bm13Index j)
  let reindex (v : ℕ → unitInterval) (i : ℕ) := v (bm13Index i)
  let F : C(unitInterval, ℝ) × (ℕ → unitInterval) → ℕ → ℕ → ℝ :=
    fun z i j => Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j)
  have hp : Measurable project := Measurable.of_eval fun i => Measurable.of_eval fun j =>
    (measurable_pi_apply (bm13Index j)).comp (measurable_pi_apply (bm13Index i))
  have hr : Measurable reindex := Measurable.of_eval fun _ => measurable_pi_apply _
  have hF : Measurable F := measurable_shifted_array
  have hmap : brownianMarkCoordinatesLaw.toMeasure.map (Prod.map id reindex) =
      brownianMarkCoordinatesLaw.toMeasure := by
    change ((VervaatBridge.law : Measure C(unitInterval, ℝ)).prod
      (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval)))).map
      (Prod.map id reindex) = _
    rw [← Measure.map_prod_map _ _ measurable_id hr, Measure.map_id,
      Measure.map_infinitePi_infinitePi_of_inj bm13Index_injective]
    rfl
  have hlaw : HasLaw project (brownianMarkCoordinatesLaw.toMeasure.map F)
      (brownianMarkCoordinatesLaw.toMeasure.map F) := by
    refine ⟨hp.aemeasurable, ?_⟩
    rw [Measure.map_map hp hF]
    change brownianMarkCoordinatesLaw.toMeasure.map (F ∘ Prod.map id reindex) = _
    rw [← Measure.map_map hF (measurable_id.prodMap hr), hmap]
  have h := hlaw.comp
    (brownianCutDistanceArray_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law hactual hP)
  change HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω)
    (cutLabel (bm13Index i)) (cutLabel (bm13Index j))) _ _ at h
  simpa only [cutLabel_bm13Index] using h

private theorem map_rooted_entry_eq_probe (i : ℕ) :
    brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
      dist (codedMarks z.1 z.2 0) (codedMarks z.1 z.2 (i + 1))) =
      brownianProbeCoordinatesLaw.toMeasure.map (brownianDistanceToProbe 0) := by
  let μ : Measure C(unitInterval, ℝ) := VervaatBridge.law
  let ν : Measure unitInterval := volume
  let νs := Measure.infinitePi (fun _ : ℕ => ν)
  let D (z : C(unitInterval, ℝ) × unitInterval) :=
    dist (Coding.root (codedExcursion z.1)) (Coding.projection (codedExcursion z.1) z.2)
  let g (z : C(unitInterval, ℝ) × (ℕ → unitInterval)) := (z.1, z.2 i)
  let f (z : (C(unitInterval, ℝ) × (ℕ → unitInterval)) × unitInterval) := (z.1.1, z.2)
  have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have hc : Measurable (fun _ : C(unitInterval, ℝ) × unitInterval => fun _ : ℕ =>
      (0 : unitInterval)) := measurable_const
  have hD : Measurable D := by
    have h := (BrownianCutDistanceLaw.measurable_distanceToProbe 0).comp
      ((measurable_fst.prodMk hc).prodMk measurable_snd)
    simpa only [D, Function.comp_def, brownianDistanceToProbe, codedMarks_zero] using h
  have hgm : (μ.prod νs).map g = μ.prod ν := by
    change (μ.prod νs).map (Prod.map id (fun z => z i)) = μ.prod ν
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i),
      Measure.map_id, Measure.infinitePi_map_eval]
  have hfm : (((μ.prod νs).prod ν).map f) = μ.prod ν := by
    change ((μ.prod νs).prod ν).map (Prod.map Prod.fst id) = μ.prod ν
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.map_id]
  have hl : (fun z : C(unitInterval, ℝ) × (ℕ → unitInterval) =>
      dist (codedMarks z.1 z.2 0) (codedMarks z.1 z.2 (i + 1))) = D ∘ g := by
    funext z
    simp only [Function.comp_apply, D, g, codedMarks_zero, codedMarks_succ]
  have hr : brownianDistanceToProbe 0 = D ∘ f := by
    funext z
    simp only [Function.comp_apply, brownianDistanceToProbe, D, f, codedMarks_zero]
  rw [hl, hr]
  change (μ.prod νs).map (D ∘ g) = ((μ.prod νs).prod ν).map (D ∘ f)
  rw [← Measure.map_map hD hg, ← Measure.map_map hD hf, hgm, hfm]

/-- The cut height of every sampled label has the Rayleigh CDF of BM13 §1.4 (eq2),
including at zero. Labels `i+1` are the iid mass marks in that check. -/
private theorem brownianCutHeight_rayleigh_of_tendsto_cayleyActualCutMatrix_law
    (hactual : ActualCutMatrixLimit P e v points ξ) (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    AEMeasurable (fun ω =>
      brownianCutDistanceArray (e ω) (v ω) (points ω) none (some i)) (P : Measure Ω) ∧
    ((P : Measure Ω).map (fun ω =>
      brownianCutDistanceArray (e ω) (v ω) (points ω) none (some i))).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2) := by
  let ev (D : ℕ → ℕ → ℝ) := D 0 (i + 1)
  have hev : Measurable ev := (measurable_pi_apply (i + 1)).comp (measurable_pi_apply 0)
  have harray := brownianCutDistanceArray_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law
    hactual hP
  have h := (hasLaw_map hev.aemeasurable).comp harray
  change HasLaw (fun ω => brownianCutDistanceArray (e ω) (v ω) (points ω) none (some i))
    _ _ at h
  refine ⟨h.aemeasurable, ?_⟩
  rw [h.map_eq, Measure.map_map hev measurable_rooted_array]
  change (brownianMarkCoordinatesLaw.toMeasure.map (fun z =>
    dist (codedMarks z.1 z.2 0) (codedMarks z.1 z.2 (i + 1)))).real (Iic x) = _
  rw [map_rooted_entry_eq_probe]
  exact (brownianDistanceToProbe_rayleigh 0 x hx).2

/-- The complete joint cut-distance matrix on `ρ,0,…,k` has the shifted iid ordinary
law of BM13 Lemma 5. The original root of [KortchemskiThevenin2023] stays in the cut
matrix as label zero.
 -/
theorem brownianCutDistanceMatrix_hasLaw_shifted
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    HasLaw (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      ((brownianMarkCoordinatesLaw.map (fun z =>
        brownianShiftedInputMatrix (k + 1) z.1 z.2) : ProbabilityMeasure _) : Measure _)
      (P : Measure Ω) := by
  exact brownianCutDistanceMatrix_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP k

/-- Annealed rerooting rewrites the ordinary side as the CRT root with `k+1` iid
mass marks. This gives the rooted matrix law used by the reconstruction of
[KortchemskiThevenin2023]. -/
theorem brownianCutDistanceMatrix_hasLaw_rooted
    (hP : IsBrownianCutRainSource P e v points ξ) (k : ℕ) :
    HasLaw (fun ω => brownianCutDistanceMatrix k (e ω) (v ω) (points ω))
      ((brownianMarkCoordinatesLaw.map (fun z =>
        brownianRootedInputMatrix (k + 1) z.1 z.2) : ProbabilityMeasure _) : Measure _)
      (P : Measure Ω) := by
  exact brownianCutDistanceMatrix_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP k

/-- Cylinder extension gives the infinite joint law for [KortchemskiThevenin2023], retaining the
original root as label zero on the cut side. The ordinary side indexes the iid marks from zero. -/
theorem brownianCutDistanceArray_hasLaw_shifted
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some i
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j))) (P : Measure Ω) := by
  exact brownianCutDistanceArray_hasLaw_shifted_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP

/-- Cylinder extension gives the infinite rooted law, retaining both the extra cut root and
the original root of [KortchemskiThevenin2023]. The ordinary side uses the CRT root followed by the
iid mass marks. -/
theorem brownianCutDistanceArray_hasLaw_rooted
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some i
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        dist (codedMarks z.1 z.2 i) (codedMarks z.1 z.2 j))) (P : Measure Ω) := by
  exact brownianCutDistanceArray_hasLaw_rooted_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP

/-- BM13 Lemma 5 with its literal iid cut targets. Drop the original-root label zero of
[KortchemskiThevenin2023] and retain
the extra cut root as BM13 index zero. On the ordinary side, index `i` is `ξ(i+1)`.
 -/
theorem brownianSampledCutDistance_hasLaw_BM13
    (hP : IsBrownianCutRainSource P e v points ξ) :
    let label : ℕ → Option ℕ := fun
      | 0 => none
      | i + 1 => some (i + 1)
    HasLaw (fun ω i j => brownianCutDistanceArray (e ω) (v ω) (points ω) (label i) (label j))
      (brownianMarkCoordinatesLaw.toMeasure.map (fun z i j =>
        Coding.codingDist (codedExcursion z.1) (z.2 i) (z.2 j))) (P : Measure Ω) := by
  exact brownianSampledCutDistance_hasLaw_BM13_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP

/-- The cut height of every sampled label has the Rayleigh CDF of BM13 §1.4 (eq2),
including at zero. Labels `i+1` are the iid mass marks in that check. -/
theorem brownianCutHeight_rayleigh (hP : IsBrownianCutRainSource P e v points ξ)
    (i : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    AEMeasurable (fun ω =>
      brownianCutDistanceArray (e ω) (v ω) (points ω) none (some i)) (P : Measure Ω) ∧
    ((P : Measure Ω).map (fun ω =>
      brownianCutDistanceArray (e ω) (v ω) (points ω) none (some i))).real (Iic x) =
        1 - Real.exp (-x ^ 2 / 2) := by
  exact brownianCutHeight_rayleigh_of_tendsto_cayleyActualCutMatrix_law
    tendsto_cayleyActualCutMatrix_law hP i x hx

end BrownianDistanceLaw

end

end BGW.Fragmentation
