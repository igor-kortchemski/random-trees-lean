/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxCayleyTail
public import BGW.Fragmentation.BrownianCutDistanceLawAuxBridge
public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput
public import BGW.Fragmentation.BrownianCutDistanceLawAuxTruncatedLimit

/-!
# The Lipschitz limsup comparison for finite Cayley cut matrices

For bounded Lipschitz tests, the actual-cut matrix of a uniform Cayley tree with a fixed input
root and iid marks is compared with the iid distance matrix on `k + 2` fresh labels.

Conditionally on the ordered targets (the input root `0` followed by the iid marks), the
cutting recursion couples the actual counts with a recursion whose output is a fresh rooted
Cayley tree. The horizon matrix of the run is the actual-cut matrix on positive clocks.
Its output matrix
has the fresh rooted law. Mixing over the marks and relabelling the fixed root, the output side
is the iid matrix law. The cutting-coupling probability bound and the uniform late-cut estimates
of `BrownianCutDistanceLawAuxCayleyTail` then bound the discrepancy uniformly in the size,
up to terms of order `T / √n` that vanish at fixed horizon.

The identification of the horizon matrix with the actual-cut matrix is the TruncatedLimit
statement `horizonDistanceMatrix_eq_cayleyActualCutMatrix`. It enters here as an explicit
hypothesis with its exact statement.
-/

@[expose] public section

namespace BGW.Fragmentation

open Set Filter Topology MeasureTheory ProbabilityTheory
open BGW.Combinatorics BGW.Combinatorics.CayleyPairDistance
open scoped ENNReal NNReal BigOperators
open scoped BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Fubini for a bounded measurable function, moving the middle coordinate outside. -/
private theorem integral_prod_middle {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure γ]
    (F : A × B × C → ℝ) (hF : Measurable F) (M : ℝ) (hM : ∀ x, ‖F x‖ ≤ M) :
    ∫ x, F x ∂α.prod (β.prod γ) = ∫ b, ∫ p, F (p.1, b, p.2) ∂α.prod γ ∂β := by
  rw [integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM))]
  have h1 (a : A) : ∫ q, F (a, q) ∂β.prod γ = ∫ b, ∫ c, F (a, b, c) ∂γ ∂β :=
    integral_prod _ (Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable
      M (ae_of_all _ fun _ => hM _))
  have hslice (b : B) : Measurable (fun p : A × C => F (p.1, b, p.2)) :=
    hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have h2 (b : B) : ∫ p, F (p.1, b, p.2) ∂α.prod γ = ∫ a, ∫ c, F (a, b, c) ∂γ ∂α :=
    integral_prod (fun p => F (p.1, b, p.2)) (Integrable.of_bound
      (hslice b).aestronglyMeasurable M (ae_of_all _ fun _ => hM _))
  simp only [h1, h2]
  refine integral_integral_swap (f := fun a b => ∫ c, F (a, b, c) ∂γ) ?_
  have hG : Measurable (fun q : (A × B) × C => F (q.1.1, q.1.2, q.2)) :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  refine Integrable.of_bound
    (hG.stronglyMeasurable.integral_prod_right' (ν := γ)).aestronglyMeasurable
    (M * γ.real univ) (ae_of_all _ fun q => ?_)
  exact norm_integral_le_of_norm_le_const (ae_of_all _ fun c => hM _)

private theorem uniformMarks_isProbability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  constructor
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top _)

private theorem pi_uniformMarks {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n)) := by
  let := uniformMarks_isProbability hn
  apply Measure.ext_of_singleton
  intro x
  simp only [Measure.pi_singleton, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
    ite_true, Finset.card_univ, Fintype.card_fin, Finset.prod_const, Fintype.card_fun,
    Nat.cast_pow, ENNReal.inv_pow]

private theorem integral_uniform_equiv {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B] (e : A ≃ B) (g : B → ℝ) :
    ∫ a, g (e a) ∂Measure.uniformOfFinset (Finset.univ : Finset A) =
      ∫ b, g b ∂Measure.uniformOfFinset (Finset.univ : Finset B) := by
  have hmap : (Measure.uniformOfFinset (Finset.univ : Finset A)).map e =
      Measure.uniformOfFinset Finset.univ := by
    apply Measure.ext_of_singleton
    intro b
    rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton _)]
    rw [show e ⁻¹' {b} = {e.symm b} from by
      ext x
      exact e.eq_symm_apply.symm]
    simp [Measure.uniformOfFinset_apply_singleton, Fintype.card_congr e]
  rw [← hmap, integral_map (measurable_of_countable e).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]

/-- Discarding clocks gives the uniform law of the tree and the marks. -/
private theorem integral_markedInput_eq_uniform {n : ℕ} (hn : 0 < n) (m : ℕ)
    (g : LabelledTree n × (Fin m → Fin n) → ℝ) :
    ∫ x, g (x.1, x.2.1) ∂cayleyMarkedInputMeasure n m =
      ∫ z, g z ∂Measure.uniformOfFinset Finset.univ := by
  have hr : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  let := isProbabilityMeasure_cayleyClockSourceLaw n hr
  have hmap : (cayleyMarkedInputMeasure n m).map (fun x => (x.1, x.2.1)) =
      Measure.uniformOfFinset Finset.univ := by
    unfold cayleyMarkedInputMeasure
    rw [show (fun x : CayleyMarkedInput n m => (x.1, x.2.1)) = Prod.map id Prod.fst from rfl,
      ← Measure.map_prod_map _ _ measurable_id measurable_fst,
      Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul, pi_uniformMarks hn,
      uniformCayleyLaw, BrownianCutDistanceLaw.uniformProduct]
  rw [← hmap, integral_map (measurable_fst.prodMk measurable_snd.fst).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]

private instance countable_natMatrix (a b : ℕ) : Countable (Matrix (Fin a) (Fin b) ℕ) :=
  inferInstanceAs (Countable (Fin a → Fin b → ℕ))

private instance finite_rawRootedOutput (n : ℕ) : Finite (RawRootedOutput n) :=
  Finite.of_injective (fun o : RawRootedOutput n => (o.graph, o.root))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp_all)

/-- The fresh rooted marked-output law from the uniform rooted Cayley tree. -/
private theorem map_rawMarkedOutput_eq {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam) (hlam : 0 < lam) :
    μ.map (fun run => rawMarkedOutput run.targets run.history) =
      (uniformRootedCayleyLaw n).map (fun z : LabelledTree n × Fin n =>
        ((⟨z.1.1, z.2⟩ : RawRootedOutput n), markedDistanceMatrix z.1.1 z.2 targets)) := by
  classical
  apply Measure.ext_of_singleton
  intro o
  rw [hμ.measure_markedOutput hlam o,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton o),
    uniformRootedCayleyLaw, Measure.uniformOfFinset_apply, freshOutputMass, tsum_fintype,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Finset.card_univ, div_eq_mul_inv]
  congr 3
  ext z
  simp

/-- The coupled output matrix has the fresh rooted Cayley law. -/
private theorem integral_scaledOutput_eq {n k : ℕ} {μ : Measure (CommonClockRun n k)}
    {targets : Fin k → Fin n} {lam : ℝ} (hμ : CommonClockLaw μ targets lam) (hlam : 0 < lam)
    (φ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ → ℝ) :
    ∫ run, φ (scaledOutputDistanceMatrix run) ∂μ =
      ∫ z, φ (fun i j => (markedDistanceMatrix z.1.1 z.2 targets i j : ℝ) / Real.sqrt n)
        ∂uniformRootedCayleyLaw n := by
  let g := fun run : CommonClockRun n k => rawMarkedOutput run.targets run.history
  let Φ := fun o : RawRootedOutput n × Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ =>
    φ (fun i j => (o.2 i j : ℝ) / Real.sqrt n)
  have hm : Measurable (fun run : CommonClockRun n k =>
      (run.input, run.targets, run.history, run.clocks)) := comap_measurable _
  have hg : Measurable g := by
    have hp : Measurable (fun run : CommonClockRun n k => (run.history, run.targets)) :=
      hm.snd.snd.fst.prodMk hm.snd.fst
    have hq : Measurable (fun p : RawCallHistory n × (Fin k → Fin n) =>
        rawMarkedOutput p.2 p.1) :=
      measurable_from_prod_countable_left fun _ => measurable_from_top
    exact hq.comp hp
  change ∫ run, Φ (g run) ∂μ = _
  rw [← integral_map hg.aemeasurable (measurable_of_countable Φ).aestronglyMeasurable,
    map_rawMarkedOutput_eq hμ hlam, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable Φ).aestronglyMeasurable]

/-- Under the common-clock law, the fixed-target actual matrix is the horizon matrix. -/
private theorem integral_actual_eq_horizon
    (hbridge : ∀ {n k : ℕ} (run : CommonClockRun n (k + 1)) (T : ℝ≥0)
      (_hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val),
      horizonDistanceMatrix run T =
        cayleyActualCutMatrix run.input (fun e => run.edgeClock e.val) run.targets T)
    {n k : ℕ} (t : Fin (k + 1) → Fin n) {lam : ℝ} (hlam : 0 < lam)
    {μ : Measure (CommonClockRun n (k + 1))} (hμ : CommonClockLaw μ t lam)
    (φ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ → ℝ) (T : ℝ≥0)
    (hψ : Measurable (fun p : LabelledTree n × (CayleyClockLabel n → ℝ) =>
      φ (cayleyActualCutMatrix p.1 (fun a => p.2 (.inl a.val)) t T))) :
    ∫ p, φ (cayleyActualCutMatrix p.1 (fun a => p.2 (.inl a.val)) t T)
        ∂(uniformCayleyLaw n).prod (cayleyClockSourceLaw n lam) =
      ∫ run, φ (horizonDistanceMatrix run T) ∂μ := by
  let := isProbabilityMeasure_cayleyClockSourceLaw n hlam
  have hm : Measurable (fun run : CommonClockRun n (k + 1) =>
      (run.input, run.targets, run.history, run.clocks)) := comap_measurable _
  let proj := fun run : CommonClockRun n (k + 1) => (run.input, run.targets, run.clocks)
  have hproj : Measurable proj := hm.fst.prodMk (hm.snd.fst.prodMk hm.snd.snd.snd)
  have hdrop : (cayleyInputClockLaw t lam).map (fun src => (src.1, src.2.2)) =
      (uniformCayleyLaw n).prod (cayleyClockSourceLaw n lam) := by
    unfold cayleyInputClockLaw
    rw [show (fun src : LabelledTree n × (Fin (k + 1) → Fin n) × (CayleyClockLabel n → ℝ) =>
        (src.1, src.2.2)) = Prod.map id Prod.snd from rfl,
      ← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      Measure.map_snd_prod, measure_univ, one_smul]
  have htar : ∀ᵐ run ∂μ, run.targets = t := by
    let S : Set (LabelledTree n × (Fin (k + 1) → Fin n) × (CayleyClockLabel n → ℝ)) :=
      (fun src => src.2.1) ⁻¹' ({t}ᶜ)
    have hS : MeasurableSet S := measurable_snd.fst (measurableSet_singleton t).compl
    have h0 : (cayleyInputClockLaw t lam) S = 0 := by
      rw [show S = univ ×ˢ ({t}ᶜ ×ˢ univ) from by ext; simp [S],
        cayleyInputClockLaw, Measure.prod_prod, Measure.prod_prod]
      simp
    rw [← hμ.2.1, Measure.map_apply hproj hS] at h0
    exact measure_eq_zero_iff_ae_notMem.mp h0 |>.mono fun run h => by simpa [proj, S] using h
  rw [← hdrop, integral_map (measurable_fst.prodMk measurable_snd.snd).aemeasurable
    hψ.aestronglyMeasurable, ← hμ.2.1, integral_map hproj.aemeasurable]
  swap
  · exact (hψ.comp (measurable_fst.prodMk measurable_snd.snd)).aestronglyMeasurable
  refine integral_congr_ae ?_
  filter_upwards [htar, hμ.2.2] with run hr hv
  change φ (cayleyActualCutMatrix run.input (fun a => run.edgeClock a.val) t T) = _
  rw [hbridge run T (fun e => hv.1 e.val), hr]

open scoped Matrix.Norms.Elementwise BoundedContinuousFunction in
/-- A Lipschitz test sees the coupled matrices differ only off the small-error event. -/
private theorem abs_integral_horizon_sub_output_le {n K : ℕ} (μ : Measure (CommonClockRun n K))
    [IsProbabilityMeasure μ] (f : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ →ᵇ ℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) (T c : ℝ) (hc : 0 ≤ c) :
    |∫ run, f (horizonDistanceMatrix run T) ∂μ - ∫ run, f (scaledOutputDistanceMatrix run) ∂μ| ≤
      L * c + 2 * ‖f‖ * (μ {run | markedDistanceError run T > c}).toReal := by
  have hnorm : Measurable (fun M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ => ‖M‖) := by
    have h : Continuous (fun M : Matrix (Fin (K + 1)) (Fin (K + 1)) ℝ => ‖M‖) := continuous_norm
    exact h.measurable
  have hsub : Measurable (fun run : CommonClockRun n K =>
      scaledOutputDistanceMatrix run - horizonDistanceMatrix run T) :=
    Measurable.of_eval_matrix _ fun _ _ => measurable_scaledOutputDistanceMatrix.eval_matrix.sub
      (measurable_horizonDistanceMatrix T).eval_matrix
  have herr : Measurable (fun run : CommonClockRun n K => markedDistanceError run T) :=
    hnorm.comp hsub
  have hE : MeasurableSet {run : CommonClockRun n K | markedDistanceError run T > c} :=
    measurableSet_lt measurable_const herr
  have hH : Measurable (fun run : CommonClockRun n K => f (horizonDistanceMatrix run T)) :=
    f.continuous.measurable.comp (measurable_horizonDistanceMatrix T)
  have hS : Measurable (fun run : CommonClockRun n K => f (scaledOutputDistanceMatrix run)) :=
    f.continuous.measurable.comp measurable_scaledOutputDistanceMatrix
  have hiH : Integrable (fun run => f (horizonDistanceMatrix run T)) μ :=
    Integrable.of_bound hH.aestronglyMeasurable ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hiS : Integrable (fun run => f (scaledOutputDistanceMatrix run)) μ :=
    Integrable.of_bound hS.aestronglyMeasurable ‖f‖ (ae_of_all _ fun _ => f.norm_coe_le_norm _)
  have hiE : Integrable
      (fun run => 2 * ‖f‖ * {run | markedDistanceError run T > c}.indicator 1 run) μ :=
    ((integrable_const (1 : ℝ)).indicator hE).const_mul _
  have hpt (run : CommonClockRun n K) :
      |f (horizonDistanceMatrix run T) - f (scaledOutputDistanceMatrix run)| ≤
        L * c + 2 * ‖f‖ * {run | markedDistanceError run T > c}.indicator 1 run := by
    rw [← Real.dist_eq]
    by_cases hr : run ∈ {run : CommonClockRun n K | markedDistanceError run T > c}
    · rw [indicator_of_mem hr, Pi.one_apply, mul_one]
      have h2 := f.dist_le_two_norm (horizonDistanceMatrix run T) (scaledOutputDistanceMatrix run)
      have hLc : 0 ≤ (L : ℝ) * c := mul_nonneg L.2 hc
      linarith
    · rw [indicator_of_notMem hr, mul_zero, add_zero]
      have hle : markedDistanceError run T ≤ c := not_lt.mp hr
      calc dist (f (horizonDistanceMatrix run T)) (f (scaledOutputDistanceMatrix run))
          ≤ L * dist (horizonDistanceMatrix run T) (scaledOutputDistanceMatrix run) :=
            hf.dist_le_mul _ _
        _ = L * markedDistanceError run T := by rw [dist_comm, dist_eq_norm]; rfl
        _ ≤ L * c := mul_le_mul_of_nonneg_left hle L.2
  rw [← integral_sub hiH hiS]
  calc _ ≤ ∫ run, |f (horizonDistanceMatrix run T) - f (scaledOutputDistanceMatrix run)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ run, ((L : ℝ) * c + 2 * ‖f‖ *
          {run | markedDistanceError run T > c}.indicator 1 run) ∂μ :=
        integral_mono (hiH.sub hiS).abs ((integrable_const _).add hiE) hpt
    _ = _ := by
        rw [integral_add (integrable_const _) hiE, integral_const, integral_const_mul,
          integral_indicator_one hE]
        simp [Measure.real]

/-- The iid matrix law, mixed over the non-root marks, is the fresh rooted Cayley law with
the fixed label zero as the first target. -/
private theorem integral_iid_eq_mixture {n : ℕ} (hn : 0 < n) (k : ℕ)
    (φ : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ → ℝ) (hφ : Continuous φ) :
    ∫ x, φ (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure n (k + 2) =
      ∫ b, ∫ z, φ (fun i j => (markedDistanceMatrix z.1.1 z.2
          (Fin.cases ⟨0, hn⟩ b : Fin (k + 1) → Fin n) i j : ℝ) / Real.sqrt n)
        ∂uniformRootedCayleyLaw n
        ∂Measure.pi (fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1
  let conj := fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ =>
    (fun i j => M (σ i) (σ j) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
  have hconj : Continuous conj :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply (σ j)).comp
      (continuous_apply (σ i))
  let ψ := φ ∘ conj
  have hψ : Measurable ψ := (hφ.comp hconj).measurable
  let I' := fun y : LabelledTree n × (Fin (k + 2) → Fin n) =>
    (fun i j => scaledCayleyDistance y.1 (y.2 i) (y.2 j) : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
  let R' := fun y : LabelledTree n × (Fin (k + 1) → Fin n) =>
    (fun i j => scaledCayleyDistance y.1 (Fin.cases ⟨0, hn⟩ y.2 i) (Fin.cases ⟨0, hn⟩ y.2 j) :
      Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ)
  let e : (LabelledTree n × (Fin (k + 2) → Fin n)) ≃ (LabelledTree n × (Fin (k + 2) → Fin n)) :=
    { toFun := fun y => (y.1, y.2 ∘ σ)
      invFun := fun y => (y.1, y.2 ∘ σ)
      left_inv := fun y => by ext <;> simp [σ, Equiv.swap_apply_self]
      right_inv := fun y => by ext <;> simp [σ, Equiv.swap_apply_self] }
  let e2 : ((LabelledTree n × Fin n) × (Fin k → Fin n)) ≃
      (LabelledTree n × (Fin (k + 1) → Fin n)) :=
    { toFun := fun w => (w.1.1, Fin.cons w.1.2 w.2)
      invFun := fun y => ((y.1, y.2 0), Fin.tail y.2)
      left_inv := fun w => by simp
      right_inv := fun y => by simp }
  have hlaw : (cayleyMarkedInputMeasure n (k + 1)).map (cayleyRootedInputMatrix hn) =
      (cayleyMarkedInputMeasure n (k + 2)).map cayleyIIDInputMatrix := by
    have h := congrArg ProbabilityMeasure.toMeasure
      (cayleyRootedInputMatrix_law_eq_iid hn (k + 1))
    exact h
  have hpts (r : Fin n) (b : Fin k → Fin n) (i : Fin (k + 2)) :
      (Fin.cases ⟨0, hn⟩ (Fin.cons r b) (σ i) : Fin n) =
        Fin.cons (α := fun _ => Fin n) r (Fin.cases ⟨0, hn⟩ b : Fin (k + 1) → Fin n) i := by
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
    · have h : σ 0 = Fin.succ 0 := by simp [σ]
      rw [h, Fin.cases_succ]
      simp only [Fin.cons_zero]
    · simp [σ]
    · have hσ : σ j.succ.succ = j.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one j)
      rw [hσ]
      simp
  have hint := integral_markedInput_eq_uniform hn (k + 2) (fun y => φ (I' y))
  change ∫ x, φ (I' (x.1, x.2.1)) ∂cayleyMarkedInputMeasure n (k + 2) = _
  rw [hint, ← integral_uniform_equiv e]
  change ∫ y, ψ (I' y) ∂Measure.uniformOfFinset Finset.univ = _
  rw [← integral_markedInput_eq_uniform hn (k + 2) (fun y => ψ (I' y))]
  change ∫ x, ψ (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure n (k + 2) = _
  rw [← integral_map (measurable_cayleyIIDInputMatrix hn (k + 2)).aemeasurable
      hψ.aestronglyMeasurable, ← hlaw,
    integral_map (measurable_cayleyRootedInputMatrix hn (k + 1)).aemeasurable
      hψ.aestronglyMeasurable]
  change ∫ x, ψ (R' (x.1, x.2.1)) ∂cayleyMarkedInputMeasure n (k + 1) = _
  let := uniformMarks_isProbability hn
  have : IsProbabilityMeasure
      (Measure.uniformOfFinset (Finset.univ : Finset (LabelledTree n × Fin n))) :=
    isProbabilityMeasure_uniformRootedCayleyLaw hn
  rw [integral_markedInput_eq_uniform hn (k + 1) (fun y => ψ (R' y)),
    ← integral_uniform_equiv e2, ← BrownianCutDistanceLaw.uniformProduct, ← pi_uniformMarks hn k,
    integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun z => ?_))
  change φ (fun i j => _) = φ (fun i j => _)
  congr 1
  funext i j
  change ((z.1.1.dist (Fin.cases ⟨0, hn⟩ (Fin.cons z.2 b) (σ i))
    (Fin.cases ⟨0, hn⟩ (Fin.cons z.2 b) (σ j)) : ℕ) : ℝ) / Real.sqrt n = _
  rw [hpts, hpts]
  rfl

open scoped Matrix.Norms.Elementwise BoundedContinuousFunction in
/-- The discrepancy at a fixed size and horizon, with the late-cut integrals bounded by `η`. -/
private theorem abs_cut_sub_fresh_le
    (hbridge : ∀ {n k : ℕ} (run : CommonClockRun n (k + 1)) (T : ℝ≥0)
      (_hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val),
      horizonDistanceMatrix run T =
        cayleyActualCutMatrix run.input (fun e => run.edgeClock e.val) run.targets T)
    {n k : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n)
    (f : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ →ᵇ ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (T : ℝ≥0) (ε η : ℝ) (hε : 0 < ε)
    (hη : ∀ a b : Fin n,
      (∫ tree, cayleyInverseSeparationFunctional T a b tree ∂uniformCayleyLaw n) < η ∧
      (a ≠ b → (∫ tree, cayleySeparationFunctional T a b tree ∂uniformCayleyLaw n) < η)) :
    |∫ x, f (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val)) (cayleyRootedMarks hn x) T)
        ∂cayleyMarkedInputMeasure n k -
      ∫ x, f (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure n (k + 2)| ≤
      L * (((2 * (k + 1) - 1 : ℕ) : ℝ) / Real.sqrt n + ε) +
        2 * ‖f‖ * (((k + 1 : ℕ) : ℝ) * (T : ℝ) / Real.sqrt n +
          (((k + 1).choose 2 : ℕ) : ℝ) * η + (((k + 1 : ℕ) : ℝ) / ε) * η) := by
  have hrate : 0 < 1 / Real.sqrt n := by positivity
  let := uniformMarks_isProbability hn
  let := isProbabilityMeasure_uniformCayleyLaw hn
  let := isProbabilityMeasure_cayleyClockSourceLaw n hrate
  let AC := (uniformCayleyLaw n).prod (cayleyClockSourceLaw n (1 / Real.sqrt n))
  let F := fun x : CayleyMarkedInput n k =>
    f (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val)) (cayleyRootedMarks hn x) T)
  have hF : Measurable F :=
    f.continuous.measurable.comp (measurable_cayleyActualCutMatrix hn k T)
  have hcut : ∫ x, F x ∂cayleyMarkedInputMeasure n k =
      ∫ b, ∫ p, F (p.1, b, p.2) ∂AC
        ∂Measure.pi (fun _ : Fin k => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) :=
    integral_prod_middle _ _ _ F hF ‖f‖ (fun _ => f.norm_coe_le_norm _)
  have key (b : Fin k → Fin n) :
      |∫ p, F (p.1, b, p.2) ∂AC -
        ∫ z, f (fun i j => (markedDistanceMatrix z.1.1 z.2
          (Fin.cases ⟨0, hn⟩ b : Fin (k + 1) → Fin n) i j : ℝ) / Real.sqrt n)
          ∂uniformRootedCayleyLaw n| ≤
      L * (((2 * (k + 1) - 1 : ℕ) : ℝ) / Real.sqrt n + ε) +
        2 * ‖f‖ * (((k + 1 : ℕ) : ℝ) * (T : ℝ) / Real.sqrt n +
          (((k + 1).choose 2 : ℕ) : ℝ) * η + (((k + 1 : ℕ) : ℝ) / ε) * η) := by
    obtain ⟨μ, hμ⟩ := exists_commonClockLaw (k := k + 1) hn (by omega)
      (Fin.cases ⟨0, hn⟩ b : Fin (k + 1) → Fin n) hrate
    let := hμ.1
    have hψ : Measurable
        (fun p : LabelledTree n × (CayleyClockLabel n → ℝ) => F (p.1, b, p.2)) :=
      hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
    have e1 : ∫ p, F (p.1, b, p.2) ∂AC = ∫ run, f (horizonDistanceMatrix run T) ∂μ :=
      integral_actual_eq_horizon hbridge _ hrate hμ f T hψ
    have e2 := integral_scaledOutput_eq hμ hrate f
    rw [e1, ← e2]
    have hc : 0 ≤ ((2 * (k + 1) - 1 : ℕ) : ℝ) / Real.sqrt n + ε := by positivity
    refine (abs_integral_horizon_sub_output_le μ f hf T _ hc).trans ?_
    have hab : (⟨0, hn⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hp := markedDistanceError_probability hn2 (by omega) μ _ hμ _ _ hab T ε T.2 hε
    obtain ⟨hinv, hsep⟩ := hη ⟨0, hn⟩ ⟨1, by omega⟩
    have hp' : (μ {run | markedDistanceError run T >
        ((2 * (k + 1) - 1 : ℕ) : ℝ) / Real.sqrt n + ε}).toReal ≤
        ((k + 1 : ℕ) : ℝ) * (T : ℝ) / Real.sqrt n +
          (((k + 1).choose 2 : ℕ) : ℝ) * η + (((k + 1 : ℕ) : ℝ) / ε) * η := by
      refine hp.trans ?_
      have hsep' := (hsep hab).le
      have hinv' := hinv.le
      gcongr
    gcongr
  have hfresh := integral_iid_eq_mixture hn k f f.continuous
  change |∫ x, F x ∂cayleyMarkedInputMeasure n k - _| ≤ _
  rw [hcut, hfresh, ← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono Integrable.of_finite (integrable_const _) key).trans ?_
  simp

open scoped Matrix.Norms.Elementwise BoundedContinuousFunction in
/-- The Lipschitz limsup comparison `tendsto_limsup_cayleyActualCutMatrix_test_sub_iid`,
conditional on the exact statement `horizonDistanceMatrix_eq_cayleyActualCutMatrix`
of the TruncatedLimit section. -/
private theorem tendsto_limsup_cayleyActualCutMatrix_test_sub_iid_of_horizonDistanceMatrix_eq
    (hbridge : ∀ {n k : ℕ} (run : CommonClockRun n (k + 1)) (T : ℝ≥0)
      (_hclock : ∀ e : run.input.1.edgeSet, 0 < run.edgeClock e.val),
      horizonDistanceMatrix run T =
        cayleyActualCutMatrix run.input (fun e => run.edgeClock e.val) run.targets T)
    (k : ℕ) (f : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ →ᵇ ℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    Tendsto (fun T : ℝ≥0 => limsup (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      let cut := ∫ x, f (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val))
          (cayleyRootedMarks hn x) T) ∂cayleyMarkedInputMeasure (n + 1) k
      let fresh := ∫ x, f (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure (n + 1) (k + 2)
      |cut - fresh|)
      atTop) atTop (𝓝 0) := by
  let u : ℝ≥0 → ℕ → ℝ := fun T n =>
    |∫ x, f (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val))
          (cayleyRootedMarks (Nat.zero_lt_succ n) x) T) ∂cayleyMarkedInputMeasure (n + 1) k -
      ∫ x, f (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure (n + 1) (k + 2)|
  change Tendsto (fun T => limsup (u T) atTop) atTop (𝓝 0)
  have hu0 (T : ℝ≥0) (n : ℕ) : 0 ≤ u T n := abs_nonneg _
  have key (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ T : ℝ≥0 in atTop, ∀ᶠ n in atTop, u T n ≤ δ := by
    let c0 : ℝ := ((2 * (k + 1) - 1 : ℕ) : ℝ)
    let K : ℝ := ((k + 1 : ℕ) : ℝ)
    let Cc : ℝ := (((k + 1).choose 2 : ℕ) : ℝ)
    let ε : ℝ := δ / (4 * (L + 1))
    have hε : 0 < ε := by positivity
    let A : ℝ := Cc + K / ε
    have hA : 0 ≤ A := by positivity
    let η : ℝ := δ / (8 * (‖f‖ + 1) * (A + 1))
    have hη : 0 < η := by positivity
    have h1 : (L : ℝ) * ε ≤ δ / 4 := by
      have hL : (0 : ℝ) ≤ L := L.2
      rw [show (L : ℝ) * ε = δ / 4 * (L / (L + 1)) by simp only [ε]; field_simp]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    have h2 : 2 * ‖f‖ * (Cc * η + K / ε * η) ≤ δ / 4 := by
      have hF : 0 ≤ ‖f‖ := norm_nonneg _
      rw [show 2 * ‖f‖ * (Cc * η + K / ε * η) =
          δ / 4 * (‖f‖ / (‖f‖ + 1) * (A / (A + 1))) by simp only [η, A]; field_simp; ring]
      refine mul_le_of_le_one_right (by positivity) ?_
      exact (mul_le_mul ((div_le_one (by positivity)).2 (by linarith))
        ((div_le_one (by positivity)).2 (by linarith)) (by positivity) zero_le_one).trans_eq
        (one_mul 1)
    filter_upwards [eventually_uniform_cayleyLateCutIntegrals η hη] with T hT
    have hlim : Tendsto (fun n : ℕ => (L * c0 + 2 * ‖f‖ * (K * T)) /
        Real.sqrt ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)),
      eventually_ge_atTop 1] with n hn hn1
    have hb := abs_cut_sub_fresh_le hbridge (Nat.zero_lt_succ n) (by omega) f hf T ε η hε
      (hT (n + 1))
    refine hb.trans ?_
    have hsplit : (L : ℝ) * (c0 / Real.sqrt ((n + 1 : ℕ) : ℝ) + ε) +
        2 * ‖f‖ * (K * (T : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) + Cc * η + K / ε * η) =
        (L * c0 + 2 * ‖f‖ * (K * T)) / Real.sqrt ((n + 1 : ℕ) : ℝ) + L * ε +
          2 * ‖f‖ * (Cc * η + K / ε * η) := by ring
    change (L : ℝ) * (c0 / Real.sqrt ((n + 1 : ℕ) : ℝ) + ε) +
        2 * ‖f‖ * (K * (T : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) + Cc * η + K / ε * η) ≤ δ
    rw [hsplit]
    linarith
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [key 1 one_pos] with T hT
    exact ha.trans_le (le_limsup_of_frequently_le (Frequently.of_forall (hu0 T))
      (isBoundedUnder_of_eventually_le hT))
  · filter_upwards [key (a / 2) (by positivity)] with T hT
    exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop (hu0 T)) hT).trans_lt
      (by linarith)

open scoped Matrix.Norms.Elementwise BoundedContinuousFunction in
/-- As the horizon increases, the limsup over size of the discrepancy in bounded Lipschitz tests
between the actual-count matrix and the fresh Cayley matrix tends to zero. Use the Cayley cutting
coupling conditionally on the ordered targets, then mix, including the fixed input root as a
target. The early-stop term is eliminated by the inner limit at fixed horizon. -/
theorem tendsto_limsup_cayleyActualCutMatrix_test_sub_iid (k : ℕ)
    (f : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ →ᵇ ℝ) {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    Tendsto (fun T : ℝ≥0 => limsup (fun n : ℕ =>
      let hn := Nat.zero_lt_succ n
      let cut := ∫ x, f (cayleyActualCutMatrix x.1 (fun a => x.2.2 (.inl a.val))
          (cayleyRootedMarks hn x) T) ∂cayleyMarkedInputMeasure (n + 1) k
      let fresh := ∫ x, f (cayleyIIDInputMatrix x) ∂cayleyMarkedInputMeasure (n + 1) (k + 2)
      |cut - fresh|)
      atTop) atTop (𝓝 0) := by
  exact tendsto_limsup_cayleyActualCutMatrix_test_sub_iid_of_horizonDistanceMatrix_eq
    horizonDistanceMatrix_eq_cayleyActualCutMatrix k f hf

end

end BGW.Fragmentation
