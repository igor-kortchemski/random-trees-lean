/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.FinitePoissonCuts
import Mathlib.Probability.Independence.InfinitePi

/-!
# Poisson random cuts on a stick exhaustion

The coordinate space `ℝ≥0 × (ℕ × ℝ)` records a time in `(0, T]`, a stable natural
stick index,
and a strict-interior offset. The intensity is the countable sum of the product time-length
measures on successive sticks. Nonpositive lengths give empty strict offset intervals and zero
restricted intensity, although their coordinate blocks remain nonempty. The intensity is zero at
`T = 0`; its total mass may otherwise be infinite, and the measure is s-finite.

One Poisson random measure has independent restrictions to singleton-stick blocks. Every finite
prefix has a measurable finite enumeration, with all prefix representations and successive
prefix-filtering permutations available on one common almost-sure event. Repetitions are retained
in the enumerations and Dirac sums; only `cutsOfPoints` converts offsets to finsets.

Following [CurienDuquesneKortchemskiManolescu2015], restriction to a compatible finite sampled
span has the expected geometry. The bridge in `BGW.Fragmentation.FinitePoissonCuts`
recovers its time-length intensity and Poisson count law. The finite-prefix matrix may be a
raw matrix: only its algebraic `stickLength` values enter this identity, while a genuine distance
matrix is needed for its geometric interpretation. Tree pushforward, random-tree mixing,
time-simple identification, and infinite-skeleton reconstruction are outside this interface.
-/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace BGW.Fragmentation

open BGW.ContinuumTrees.RealTree BGW.Fragmentation.FiniteCuts BGW.Probability

/-- The coordinate set `{p | p.2.1 < n}` of cuts on the first `n` sticks. This is definitionally
the old-stick set used by `timeLengthIntensity_restrict_old` and `exists_finitePoissonCuts`;
clients can expose that equality with `show` or `unfold`. -/
def stickExhaustionPrefix (n : ℕ) : Set (ℝ≥0 × (ℕ × ℝ)) :=
  {p | p.2.1 < n}

/-- The coordinate set `{p | p.2.1 = k}` of cuts on the single stick `k`. -/
def stickExhaustionBlock (k : ℕ) : Set (ℝ≥0 × (ℕ × ℝ)) :=
  {p | p.2.1 = k}

/-- Membership in a finite stick prefix is exactly the natural-index bound. -/
@[simp] theorem mem_stickExhaustionPrefix {n : ℕ} {p : ℝ≥0 × (ℕ × ℝ)} :
    p ∈ stickExhaustionPrefix n ↔ p.2.1 < n := by
  rfl

/-- Membership in a singleton stick block is exactly equality of natural indices. -/
@[simp] theorem mem_stickExhaustionBlock {k : ℕ} {p : ℝ≥0 × (ℕ × ℝ)} :
    p ∈ stickExhaustionBlock k ↔ p.2.1 = k := by
  rfl

/-- Every finite stick prefix is measurable. -/
theorem measurableSet_stickExhaustionPrefix (n : ℕ) :
    MeasurableSet (stickExhaustionPrefix n) := by
  exact measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const

/-- Every singleton stick block is measurable. -/
theorem measurableSet_stickExhaustionBlock (k : ℕ) :
    MeasurableSet (stickExhaustionBlock k) := by
  exact (measurableSet_singleton k).preimage (measurable_fst.comp measurable_snd)

/-- Product time-length intensity on all successive strict stick interiors. A nonpositive length
gives an empty strict offset interval and zero restricted intensity, `T = 0` gives the zero
measure, and infinite total mass is allowed: the measure is s-finite. -/
noncomputable def stickExhaustionIntensity (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    Measure (ℝ≥0 × (ℕ × ℝ)) :=
  Measure.sum fun k =>
    (lebNN.restrict (Ioc 0 T)).prod
      ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k))))

/-- At time zero the whole stick-exhaustion intensity vanishes. -/
@[simp] theorem stickExhaustionIntensity_zero_time (ℓ : ℕ → ℝ) :
    stickExhaustionIntensity 0 ℓ = 0 := by
  simp [stickExhaustionIntensity]

/-- The mass of one singleton stick block is the time horizon times its nonnegative length. -/
theorem stickExhaustionIntensity_block (T : ℝ≥0) (ℓ : ℕ → ℝ) (k : ℕ) :
    stickExhaustionIntensity T ℓ (stickExhaustionBlock k) =
      (T : ℝ≥0∞) * ENNReal.ofReal (ℓ k) := by
  have hblock : stickExhaustionBlock k = univ ×ˢ ({k} ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
  rw [stickExhaustionIntensity, Measure.sum_apply _ (measurableSet_stickExhaustionBlock k),
    tsum_eq_single k]
  · rw [hblock, Measure.prod_prod, Measure.prod_prod]
    simp [Real.volume_Ioo, lebNN_Ioc]
  · intro j hjk
    rw [hblock, Measure.prod_prod, Measure.prod_prod]
    simp [hjk]

/-- A nonpositive successive length gives a zero restricted stick block, not an empty coordinate
block. -/
theorem stickExhaustionIntensity_restrict_block_of_nonpos
    (T : ℝ≥0) (ℓ : ℕ → ℝ) {k : ℕ} (hk : ℓ k ≤ 0) :
    (stickExhaustionIntensity T ℓ).restrict (stickExhaustionBlock k) = 0 := by
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  have hblock : stickExhaustionBlock k = univ ×ˢ ({k} ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
  rw [stickExhaustionIntensity,
    Measure.restrict_sum _ (measurableSet_stickExhaustionBlock k)]
  have hterm (j : ℕ) :
      (((lebNN.restrict (Ioc 0 T)).prod
        ((Measure.dirac j).prod (volume.restrict (Ioo 0 (ℓ j))))).restrict
          (stickExhaustionBlock k)) = 0 := by
    by_cases hjk : j = k
    · subst j
      rw [hblock, ← Measure.prod_restrict, ← Measure.prod_restrict]
      simp [Ioo_eq_empty (not_lt_of_ge hk)]
    · rw [hblock, ← Measure.prod_restrict, ← Measure.prod_restrict]
      simp [hjk]
  simp_rw [hterm]
  simp

/-- The total intensity is the time horizon times the sum of all nonnegative successive lengths.
For `0 < T`, infinitely many unit sticks have infinite total intensity; at `T = 0` the intensity
is zero even when that length sum is infinite. -/
theorem stickExhaustionIntensity_univ (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    stickExhaustionIntensity T ℓ univ =
      (T : ℝ≥0∞) * ∑' k, ENNReal.ofReal (ℓ k) := by
  rw [stickExhaustionIntensity, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (k : ℕ) :
      ((lebNN.restrict (Ioc 0 T)).prod
        ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k))))) univ =
          (T : ℝ≥0∞) * ENNReal.ofReal (ℓ k) := by
    rw [← univ_prod_univ, Measure.prod_prod, ← univ_prod_univ, Measure.prod_prod]
    simp [Real.volume_Ioo, lebNN_Ioc]
  simp_rw [hterm]
  exact ENNReal.tsum_mul_left

/-- The mass of a finite stick prefix is the time horizon times its finite length sum, including
the empty sum for prefix zero. -/
theorem stickExhaustionIntensity_prefix (T : ℝ≥0) (ℓ : ℕ → ℝ) (n : ℕ) :
    stickExhaustionIntensity T ℓ (stickExhaustionPrefix n) =
      (T : ℝ≥0∞) * ∑ i : Fin n, ENNReal.ofReal (ℓ i) := by
  classical
  have hprefix : stickExhaustionPrefix n = univ ×ˢ (Iio n ×ˢ (univ : Set ℝ)) := by
    ext p
    simp
  rw [stickExhaustionIntensity, Measure.sum_apply _ (measurableSet_stickExhaustionPrefix n)]
  have hterm (k : ℕ) :
      ((lebNN.restrict (Ioc 0 T)).prod
        ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k)))))
          (stickExhaustionPrefix n) =
        if k < n then (T : ℝ≥0∞) * ENNReal.ofReal (ℓ k) else 0 := by
    rw [hprefix, Measure.prod_prod, Measure.prod_prod]
    by_cases hk : k < n <;> simp [hk, Real.volume_Ioo, lebNN_Ioc]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
    simp [show ¬k < n by simpa using hk])]
  rw [Fin.sum_univ_eq_sum_range (fun k => ENNReal.ofReal (ℓ k)) n, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]

/-- If the first `n` successive lengths are the algebraic `stickLength` values of a raw matrix
`D`, restriction to the first `n` natural stick indices recovers `timeLengthIntensity T D`.
A genuine distance matrix is needed for the geometric interpretation, not for this equality. -/
theorem stickExhaustionIntensity_restrict {n : ℕ} (T : ℝ≥0) (ℓ : ℕ → ℝ)
    (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hℓ : ∀ i : Fin n, ℓ i = stickLength D i) :
    (stickExhaustionIntensity T ℓ).restrict (stickExhaustionPrefix n) =
      timeLengthIntensity T D := by
  classical
  let _ : IsFiniteMeasure (lebNN.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, lebNN_Ioc]; simp⟩
  let B : Set (ℕ × ℝ) := {p | p.1 < n}
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_const
  have hprefix : stickExhaustionPrefix n = univ ×ˢ B := by
    ext p
    simp [B]
  rw [hprefix, stickExhaustionIntensity, timeLengthIntensity, ← Measure.prod_sum_right,
    ← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  congr 1
  rw [Measure.restrict_sum _ hB, stickIntensity, ← Measure.sum_fintype]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  have hterm (k : ℕ) :
      (((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k)))).restrict B) A =
        if k < n then
          ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k)))) A else 0 := by
    have hBeq : B = Iio n ×ˢ (univ : Set ℝ) := by
      ext p
      simp [B]
    rw [hBeq, ← Measure.prod_restrict, Measure.restrict_univ]
    by_cases hk : k < n <;> simp [restrict_dirac, hk]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
    simp [show ¬k < n by simpa using hk]), tsum_fintype]
  simp_rw [← hℓ]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((Measure.dirac k).prod (volume.restrict (Ioo 0 (ℓ k)))) A) n]
  apply Finset.sum_congr rfl
  intro k hk
  simp [Finset.mem_range.mp hk]

private lemma singleton_poisson_succ_aux (r : ℝ≥0) (n : ℕ) :
    (↑(n + 1) : ℝ≥0∞) * poissonMeasure r {n + 1} =
      (r : ℝ≥0∞) * poissonMeasure r {n} := by
  have hw (m : ℕ) :
      poissonMeasure r {m} = ENNReal.ofReal (Real.exp (-(r : ℝ))) *
        (r : ℝ≥0∞) ^ m / (m.factorial : ℝ≥0∞) := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
    simp
  rw [hw, hw, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  calc
    _ = (ENNReal.ofReal (Real.exp (-(r : ℝ))) * (r : ℝ≥0∞) ^ n * r /
        (n.factorial : ℝ≥0∞)) * ((n + 1 : ℕ) : ℝ≥0∞) /
        ((n + 1 : ℕ) : ℝ≥0∞) := by
      rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp))]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [ENNReal.mul_div_cancel_right (by positivity) (by simp)]
      simp only [div_eq_mul_inv]
      ring
private lemma lintegral_natCast_poisson (r : ℝ≥0) :
    ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  have hterm (n : ℕ) : ENNReal.ofReal (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
      (n.factorial : ℝ)) * (n : ℝ≥0∞) = (n : ℝ≥0∞) * poissonMeasure r {n} := by
    rw [mul_comm, poissonMeasure_singleton]
  simp_rw [hterm]
  change (∑' n : ℕ, (n : ℝ≥0∞) * poissonMeasure r ({n} : Set ℕ)) = (r : ℝ≥0∞)
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  simp_rw [singleton_poisson_succ_aux]
  rw [ENNReal.tsum_mul_left]
  have hsum : (∑' n : ℕ, poissonMeasure r ({n} : Set ℕ)) = 1 := by
    rw [← measure_iUnion (fun _ _ hij => Set.disjoint_singleton.mpr hij)
      (fun _ => measurableSet_singleton _), Set.iUnion_of_singleton, measure_univ]
  rw [hsum, mul_one]
private noncomputable def listCount {M : Type*} (A : Set M) (points : List M) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length
private lemma list_dirac_mass {M : Type*} [MeasurableSpace M]
    (points : List M) {A : Set M} (hA : MeasurableSet A) :
    (points.map Measure.dirac).sum A = listCount A points := by
  classical
  induction points with
  | nil => simp [listCount]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, listCount, Nat.cast_add, add_comm]
private noncomputable def prmCount {M : Type*} [MeasurableSpace M]
    (μ : Measure M) (A : Set M) : ℕ :=
  ⌊ENNReal.toNNReal (μ A)⌋₊
private lemma ae_count_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {A : Set M} (hA : MeasurableSet A)
    (hc : ∀ᵐ ω ∂P, ∃ L : List M, (ξ ω).restrict A = (L.map Measure.dirac).sum) :
    ∀ᵐ ω ∂P, (prmCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hc] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure M => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, list_dirac_mass _ hA] at hmass
  rw [prmCount, hmass]
  simp
private lemma ae_natCount_cast {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hfin : η A < ⊤) : ∀ᵐ ω ∂P, (prmCount (ξ ω) A : ℝ≥0∞) = ξ ω A :=
  ae_count_cast hA (hξ.counting A hA hfin)
private lemma lintegral_prm_mass {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    {P : Measure Ω} {ξ : Ω → Measure M} {η : Measure M}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set M} (hA : MeasurableSet A)
    (hfin : η A < ⊤) :
    ∫⁻ ω, ξ ω A ∂P = ((η A).toNNReal : ℝ≥0∞) := by
  have hm : Measurable (fun ω => prmCount (ξ ω) A) :=
    Measurable.nat_floor ((Measure.measurable_coe hA).comp hξ.measurable).ennreal_toNNReal
  calc
    (∫⁻ ω, ξ ω A ∂P) = ∫⁻ ω, (prmCount (ξ ω) A : ℝ≥0∞) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [ae_natCount_cast hξ hA hfin] with ω hω
      exact hω.symm
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂P.map (fun ω => prmCount (ξ ω) A) := by
      rw [lintegral_map (measurable_from_nat : Measurable (fun n : ℕ => (n : ℝ≥0∞))) hm]
    _ = ∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure (η A).toNNReal := by
      rw [show P.map (fun ω => prmCount (ξ ω) A) =
        poissonMeasure (η A).toNNReal by exact hξ.poisson A hA hfin]
    _ = _ := by rw [lintegral_natCast_poisson, ENNReal.coe_toNNReal hfin.ne]
section CountableSuperposition
variable {M : Type*} [MeasurableSpace M]
variable {Ω : ℕ → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
variable (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
variable (ξ : ∀ i, Ω i → Measure M) (η : ℕ → Measure M)
private lemma ae_infinitePi_eval {i : ℕ} {p : Ω i → Prop}
    (h : ∀ᵐ x ∂P i, p x) :
    ∀ᵐ ω ∂Measure.infinitePi P, p (ω i) := by
  have h' : ∀ᵐ x ∂(Measure.infinitePi P).map (fun ω : (∀ i, Ω i) => ω i), p x := by
    rwa [Measure.infinitePi_map_eval]
  exact mem_ae_of_mem_ae_map (measurable_pi_apply i).aemeasurable h'
omit [∀ i, IsProbabilityMeasure (P i)] in
private lemma measurable_sum_prm (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i)) :
    Measurable (fun ω : (∀ i, Ω i) => Measure.sum fun i => ξ i (ω i)) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [Measure.sum_apply _ hA]
  exact Measurable.tsum fun i =>
    (((Measure.measurable_coe hA).comp (hξ i).measurable).comp (measurable_pi_apply i))
private lemma ae_sum_mass_lt_top (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) :
    ∀ᵐ ω ∂Measure.infinitePi P, (Measure.sum fun i => ξ i (ω i)) A < ⊤ := by
  have hfin' : (Measure.sum η) A ≠ ⊤ := hfin.ne
  rw [Measure.sum_apply _ hA] at hfin'
  have hfi (i : ℕ) : η i A ≠ ⊤ :=
    ENNReal.ne_top_of_tsum_ne_top hfin' i
  have heval (i : ℕ) :
      (∫⁻ ω, ξ i (ω i) A ∂Measure.infinitePi P) = ((η i A).toNNReal : ℝ≥0∞) := by
    calc
      _ = ∫⁻ x, ξ i x A ∂(Measure.infinitePi P).map (fun ω : (∀ i, Ω i) => ω i) :=
        (lintegral_map ((Measure.measurable_coe hA).comp (hξ i).measurable)
          (measurable_pi_apply i)).symm
      _ = _ := by
        rw [Measure.infinitePi_map_eval]
        exact lintegral_prm_mass (hξ i) hA (hfi i).lt_top
  apply ae_lt_top'
  · exact ((Measure.measurable_coe hA).comp (measurable_sum_prm P ξ η hξ)).aemeasurable
  simp only [Measure.sum_apply _ hA]
  rw [lintegral_tsum]
  · simp_rw [heval]
    let f : ℕ → ℝ≥0 := fun i => (η i A).toNNReal
    have hs : Summable f := ENNReal.summable_toNNReal_of_tsum_ne_top hfin'
    change (∑' i, (f i : ℝ≥0∞)) ≠ ⊤
    rw [← ENNReal.coe_tsum hs]
    exact ENNReal.coe_ne_top
  · intro i
    exact (((Measure.measurable_coe hA).comp (hξ i).measurable).comp
      (measurable_pi_apply i)).aemeasurable
omit [∀ i, IsProbabilityMeasure (P i)] in
private lemma measurable_prmCount_eval (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (i : ℕ) :
    Measurable (fun ω : (∀ i, Ω i) => prmCount (ξ i (ω i)) A) := by
  exact Measurable.nat_floor ((((Measure.measurable_coe hA).comp
    (hξ i).measurable).comp (measurable_pi_apply i)).ennreal_toNNReal)
private lemma hasLaw_prmCount_eval
    (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) {i : ℕ} (hfi : η i A < ⊤) :
    HasLaw (fun ω : (∀ i, Ω i) => prmCount (ξ i (ω i)) A)
      (poissonMeasure (η i A).toNNReal) (Measure.infinitePi P) := by
  refine ⟨(measurable_prmCount_eval P ξ η hξ hA i).aemeasurable, ?_⟩
  change (Measure.infinitePi P).map
    ((fun x => prmCount (ξ i x) A) ∘ (fun ω : (∀ i, Ω i) => ω i)) = _
  have hm : Measurable (fun x => prmCount (ξ i x) A) :=
    Measurable.nat_floor ((Measure.measurable_coe hA).comp (hξ i).measurable).ennreal_toNNReal
  rw [← Measure.map_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval]
  exact (hξ i).poisson A hA hfi
private lemma map_prmCount_sum_range
    (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) (n : ℕ) :
    (Measure.infinitePi P).map (fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A) =
      poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal) := by
  let _ : ∀ i, IsProbabilityMeasure (P i) := inferInstance
  rw [Measure.sum_apply _ hA] at hfin
  have hfi (i : ℕ) : η i A < ⊤ := (ENNReal.ne_top_of_tsum_ne_top hfin.ne i).lt_top
  induction n with
  | zero =>
    let _ : IsProbabilityMeasure (Measure.infinitePi P) := inferInstance
    have hp0 : poissonMeasure 0 = Measure.dirac 0 := by
      apply Measure.ext_iff_singleton.mpr
      intro m
      cases m <;> simp [poissonMeasure_singleton]
    simp [hp0]
  | succ n ih =>
    have hm (i : ℕ) := measurable_prmCount_eval P ξ η hξ hA i
    have hm0 (i : ℕ) : Measurable (fun x : Ω i => prmCount (ξ i x) A) :=
      Measurable.nat_floor ((Measure.measurable_coe hA).comp (hξ i).measurable).ennreal_toNNReal
    have hind : iIndepFun (fun i ω => prmCount (ξ i (ω i)) A)
        (Measure.infinitePi P) := iIndepFun_infinitePi (P := P) hm0
    have hfun : (∑ i ∈ Finset.range n, fun (ω : (∀ i, Ω i)) =>
        prmCount (ξ i (ω i)) A) =
        (fun (ω : (∀ i, Ω i)) => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A) := by
      funext (ω : (∀ i, Ω i))
      simp
    have hsum : HasLaw (∑ i ∈ Finset.range n, fun ω => prmCount (ξ i (ω i)) A)
        (poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal))
        (Measure.infinitePi P) := by
      rw [hfun]
      exact ⟨Finset.measurable_sum _ (fun i _ => hm i) |>.aemeasurable, ih⟩
    have hnew := (hind.indepFun_sum_range_succ hm n).hasLaw_add_poissonMeasure
      hsum (hasLaw_prmCount_eval P ξ η hξ hA (hfi n))
    rw [hfun] at hnew
    have hadd : ((fun (ω : (∀ i, Ω i)) => ∑ i ∈ Finset.range n,
        prmCount (ξ i (ω i)) A) + fun ω => prmCount (ξ n (ω n)) A) =
        (fun ω => (∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A) +
          prmCount (ξ n (ω n)) A) := by
      rfl
    rw [hadd] at hnew
    simpa only [Finset.sum_range_succ] using hnew.map_eq
private lemma exists_list_dirac_sum_finset {ι : Type*} (s : Finset ι) (L : ι → List M) :
    ∃ points : List M, (points.map Measure.dirac).sum =
      ∑ i ∈ s, ((L i).map Measure.dirac).sum := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨[], by simp⟩
  | @insert a s ha ih =>
    obtain ⟨points, hpoints⟩ := ih
    refine ⟨L a ++ points, ?_⟩
    rw [Finset.sum_insert ha]
    simp [hpoints]
private lemma counting_sum_prm (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) :
    ∀ᵐ ω ∂Measure.infinitePi P, ∃ points : List M,
      (Measure.sum fun i => ξ i (ω i)).restrict A = (points.map Measure.dirac).sum := by
  have hfinGlobal := hfin
  rw [Measure.sum_apply _ hA] at hfin
  have hfi (i : ℕ) : η i A < ⊤ := (ENNReal.ne_top_of_tsum_ne_top hfin.ne i).lt_top
  have hrep (i : ℕ) : ∀ᵐ ω ∂Measure.infinitePi P, ∃ points : List M,
      (ξ i (ω i)).restrict A = (points.map Measure.dirac).sum :=
    ae_infinitePi_eval P ((hξ i).counting A hA (hfi i))
  rw [← ae_all_iff] at hrep
  filter_upwards [hrep, ae_sum_mass_lt_top P ξ η hξ hA hfinGlobal] with ω hω hωfin
  choose L hL using hω
  have hmass (i : ℕ) : ((L i).map Measure.dirac).sum A = listCount A (L i) :=
    list_dirac_mass _ hA
  have heval (i : ℕ) : ((L i).map Measure.dirac).sum A = ξ i (ω i) A := by
    rw [← hL, Measure.restrict_apply hA, Set.inter_self]
  have hsum : (Measure.sum fun i => ((L i).map Measure.dirac).sum) A < ⊤ := by
    rw [Measure.sum_apply _ hA]
    simp_rw [heval]
    rw [← Measure.sum_apply _ hA]
    exact hωfin
  rw [Measure.sum_apply _ hA] at hsum
  have hfinite : {i | listCount A (L i) ≠ 0}.Finite := by
    have hf := ENNReal.finite_const_le_of_tsum_ne_top hsum.ne (ε := 1) one_ne_zero
    apply hf.subset
    intro i hi
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hmass]
    exact_mod_cast Nat.pos_of_ne_zero hi
  obtain ⟨points, hpoints⟩ := exists_list_dirac_sum_finset hfinite.toFinset L
  refine ⟨points, ?_⟩
  rw [Measure.restrict_sum _ hA]
  simp_rw [hL]
  rw [hpoints]
  apply Measure.ext
  intro B hB
  rw [Measure.sum_apply _ hB, Measure.coe_finsetSum, Finset.sum_apply,
    tsum_eq_sum (s := hfinite.toFinset)]
  intro i hi
  have hz : listCount A (L i) = 0 := by
    by_contra hne
    exact hi (hfinite.mem_toFinset.mpr hne)
  have hzA : ((L i).map Measure.dirac).sum A = 0 := by simp [hmass, hz]
  have hrestr : ((L i).map Measure.dirac).sum =
      (((L i).map Measure.dirac).sum).restrict A := by
    rw [← hL, Measure.restrict_restrict hA, Set.inter_self]
  have hzero : ((L i).map Measure.dirac).sum = 0 := by
    rw [hrestr, Measure.restrict_eq_zero]
    exact hzA
  rw [hzero]
  simp only [Measure.coe_zero, Pi.zero_apply]
end CountableSuperposition
private lemma poissonMeasure_Iic_eq_sum (r : ℝ≥0) (q : ℕ) :
    poissonMeasure r (Iic q) = ∑ n ∈ Finset.range (q + 1), poissonMeasure r {n} := by
  have hset : Iic q = ⋃ n : Fin (q + 1), ({(n : ℕ)} : Set ℕ) := by
    ext n
    simp
  rw [hset, measure_iUnion]
  · rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun n => poissonMeasure r {n}) (q + 1)]
  · intro i j hij
    exact Set.disjoint_singleton.mpr (fun h => hij (Fin.ext h))
  · exact fun _ => measurableSet_singleton _
private lemma tendsto_poissonMeasure_Iic (q : ℕ) (r : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => poissonMeasure r (Iic q)) (nhds r)
      (nhds (poissonMeasure r (Iic q))) := by
  simp_rw [poissonMeasure_Iic_eq_sum, poissonMeasure_singleton]
  apply tendsto_finsetSum
  intro n hn
  apply ENNReal.continuous_ofReal.continuousAt.comp
  fun_prop
section PrefixThresholdProduct
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
private lemma measure_sum_range_Iic
    {k : ℕ} (f : ℕ → Fin k → W → ℕ)
    (hm : ∀ i j, Measurable (f i j))
    (hind : iIndepFun (fun (p : ℕ × Fin k) ω => f p.1 p.2 ω) μ)
    (J : Finset (Fin k)) (q : Fin k → ℕ) (n : ℕ) :
    μ (⋂ j ∈ J, (fun ω => ∑ i : Fin n, f i j ω) ⁻¹' Iic (q j)) =
      ∏ j ∈ J, μ ((fun ω => ∑ i : Fin n, f i j ω) ⁻¹' Iic (q j)) := by
  classical
  induction k generalizing n with
  | zero =>
    have hJ : J = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j => Fin.elim0 j
    subst J
    simp
  | succ k ih =>
    let F : Fin (k + 1) → W → ℕ := fun j ω => ∑ i : Fin n, f i j ω
    have ih' := ih (fun i j => f i j.succ) (fun i j => hm i j.succ)
      (hind.precomp (g := fun p : ℕ × Fin k => (p.1, p.2.succ)) (fun p r h => by
        cases p
        cases r
        simp_all))
    let S : Finset (ℕ × Fin (k + 1)) := Finset.range n ×ˢ {0}
    let T : Finset (ℕ × Fin (k + 1)) := Finset.range n ×ˢ (Finset.univ.erase 0)
    have hST : Disjoint S T := by
      apply Finset.disjoint_left.mpr
      intro p hpS hpT
      have hp0 : p.2 = 0 := by simpa [S] using (Finset.mem_product.mp hpS).2
      have hpne : p.2 ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hpT).2).1
      exact hpne hp0
    have hvec := hind.indepFun_finset S T hST (fun p => hm p.1 p.2)
    let g0 : (S → ℕ) → ℕ := fun v => ∑ i : Fin n,
      v ⟨(i, 0), by simp [S, i.isLt]⟩
    let gR : (T → ℕ) → Fin k → ℕ := fun v j => ∑ i : Fin n,
      v ⟨(i, j.succ), by simp [T, Fin.succ_ne_zero, i.isLt]⟩
    have hg0 : Measurable g0 := Finset.measurable_sum _ (fun i hi =>
      measurable_pi_apply (⟨(i, 0), by
        simp [S, i.isLt]⟩ : S))
    have hgR : Measurable gR := measurable_pi_iff.mpr fun j =>
      Finset.measurable_sum _ (fun i hi =>
        measurable_pi_apply (⟨(i, j.succ), by
          simp [T, Fin.succ_ne_zero, i.isLt]⟩ : T))
    have hhead : IndepFun (F 0) (fun ω (j : Fin k) => F j.succ ω) μ := by
      have hcomp := hvec.comp hg0 hgR
      exact hcomp
    by_cases h0 : 0 ∈ J
    · let K : Finset (Fin k) := J.preimage Fin.succ (Fin.succ_injective k).injOn
      have hK : K.image Fin.succ = J.erase 0 := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero _, Finset.mem_preimage.mp hi⟩
        · intro hj
          have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
          obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr
            (Finset.mem_erase.mp hj).2, rfl⟩
      have hJ : J = insert 0 (K.image Fin.succ) := by rw [hK, Finset.insert_erase h0]
      have hzero : 0 ∉ K.image Fin.succ := by simp
      have hrest := ih' K (fun j => q j.succ) n
      have hrestF : μ (⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) =
          ∏ j ∈ K, μ (F j.succ ⁻¹' Iic (q j.succ)) := hrest
      have hset : (⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) =
          (fun ω (j : Fin k) => F j.succ ω) ⁻¹' Set.pi (K : Set (Fin k))
            (fun j => Iic (q j.succ)) := by
        ext ω
        simp
      have hheadMeasure := hhead.measure_inter_preimage_eq_mul
        (Iic (q 0)) (Set.pi (K : Set (Fin k)) (fun j => Iic (q j.succ)))
        measurableSet_Iic (MeasurableSet.pi (Set.to_countable _) (fun j hj => measurableSet_Iic))
      rw [hJ, Finset.set_biInter_insert, Finset.prod_insert hzero,
        Finset.set_biInter_finset_image, Finset.prod_image (Fin.succ_injective k).injOn]
      change μ (F 0 ⁻¹' Iic (q 0) ∩ ⋂ j ∈ K, F j.succ ⁻¹' Iic (q j.succ)) = _
      rw [hset, hheadMeasure, ← hset, hrestF]
    · let K : Finset (Fin k) := J.preimage Fin.succ (Fin.succ_injective k).injOn
      have hK : K.image Fin.succ = J := by
        ext j
        constructor
        · intro hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_preimage.mp hi
        · intro hj
          have hj0 : j ≠ 0 := fun h => h0 (h ▸ hj)
          obtain ⟨i, rfl⟩ := (Fin.eq_zero_or_eq_succ j).resolve_left hj0
          exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr hj, rfl⟩
      rw [← hK, Finset.set_biInter_finset_image,
        Finset.prod_image (Fin.succ_injective k).injOn]
      exact ih' K (fun j => q j.succ) n
end PrefixThresholdProduct
private lemma measure_threshold_limit {W ι : Type*} [MeasurableSpace W] {μ : Measure W}
    [IsFiniteMeasure μ] (J : Finset ι) (E : ι → Set W) (S : ℕ → ι → Set W)
    (hm : ∀ n j, MeasurableSet (S n j)) (ha : ∀ j, Antitone (fun n => S n j))
    (he : ∀ j, E j =ᵐ[μ] ⋂ n, S n j)
    (hj : (⋂ j ∈ J, E j) =ᵐ[μ] ⋂ n, ⋂ j ∈ J, S n j)
    (hp : ∀ n, μ (⋂ j ∈ J, S n j) = ∏ j ∈ J, μ (S n j)) :
    μ (⋂ j ∈ J, E j) = ∏ j ∈ J, μ (E j) := by
  have hsingle (U : ℕ → Set W) (hU : ∀ n, MeasurableSet (U n)) (hanti : Antitone U)
      (V : Set W) (hV : V =ᵐ[μ] ⋂ n, U n) :
      Tendsto (fun n => μ (U n)) atTop (nhds (μ V)) := by
    rw [measure_congr hV]
    exact tendsto_measure_iInter_atTop (fun n => (hU n).nullMeasurableSet)
      hanti ⟨0, measure_ne_top _ _⟩
  have hleft := hsingle (fun n => ⋂ j ∈ J, S n j)
    (fun n => J.measurableSet_biInter fun j _ => hm n j)
    (fun _ _ hab _ hw => mem_iInter₂.mpr fun j hj' => ha j hab (mem_iInter₂.mp hw j hj')) _ hj
  have hright := ENNReal.tendsto_finsetProd_of_ne_top J
    (fun j _ => hsingle (fun n => S n j) (fun n => hm n j) (ha j) _ (he j))
    (fun j _ => measure_ne_top μ (E j))
  simp_rw [hp] at hleft
  exact tendsto_nhds_unique hleft hright
private lemma indep_of_nat_thresholds {W ι : Type*} [MeasurableSpace W] {μ : Measure W}
    (F : ι → W → ℕ) (hm : ∀ j, Measurable (F j))
    (h : ∀ (J : Finset ι) (q : ι → ℕ), μ (⋂ j ∈ J, F j ⁻¹' Iic (q j)) =
      ∏ j ∈ J, μ (F j ⁻¹' Iic (q j))) : iIndepFun F μ := by
  classical
  rw [iIndepFun_iff_iIndep]
  let C (j : ι) : Set (Set W) := preimage (F j) '' range Iic
  refine iIndepSets.iIndep (fun j => (hm j).comap_le) C
    (fun j => isPiSystem_Iic.comap (F j)) (fun j => ?_) ?_
  · have hnat : Nat.instMeasurableSpace = borel ℕ := BorelSpace.measurable_eq
    rw [hnat, borel_eq_generateFrom_Iic, MeasurableSpace.comap_generateFrom]
  · rw [iIndepSets_iff]
    intro J E hE
    have hex (j : ι) : ∃ q : ℕ, j ∈ J → E j = F j ⁻¹' Iic q := by
      by_cases hj : j ∈ J
      · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hE j hj
        exact ⟨q, fun _ => hq.symm⟩
      · exact ⟨0, fun hj' => (hj hj').elim⟩
    choose q hq using hex
    rw [show (⋂ j ∈ J, E j) = ⋂ j ∈ J, F j ⁻¹' Iic (q j) by
      ext w; simp only [mem_iInter₂]; exact forall_congr' fun j => forall_congr' fun hj =>
        by rw [hq j hj], Finset.prod_congr rfl (fun j hj => congrArg μ (hq j hj))]
    exact h J q
section SuperpositionLaws
variable {M : Type*} [MeasurableSpace M]
variable {Ω : ℕ → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)}
variable (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
variable (ξ : ∀ i, Ω i → Measure M) (η : ℕ → Measure M)
private lemma ae_threshold_sum_prm
    (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {k : ℕ} (A : Fin k → Set M) (hA : ∀ j, MeasurableSet (A j))
    (hfin : ∀ j, (Measure.sum η) (A j) < ⊤) (J : Finset (Fin k)) (q : Fin k → ℕ) :
    (⋂ j ∈ J, (fun ω => prmCount (Measure.sum fun i => ξ i (ω i)) (A j)) ⁻¹'
      Iic (q j)) =ᵐ[Measure.infinitePi P]
    ⋂ n, ⋂ j ∈ J, (fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j)) ⁻¹'
      Iic (q j) := by
  have hfi (i : ℕ) (j : Fin k) : η i (A j) < ⊤ := by
    have h := hfin j
    rw [Measure.sum_apply _ (hA j)] at h
    exact (ENNReal.ne_top_of_tsum_ne_top h.ne i).lt_top
  have hc : ∀ᵐ ω ∂Measure.infinitePi P, ∀ i j,
      (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞) = ξ i (ω i) (A j) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact ae_infinitePi_eval P (ae_natCount_cast (hξ i) (hA j) (hfi i j))
  have hg : ∀ᵐ ω ∂Measure.infinitePi P, ∀ j,
      (prmCount (Measure.sum fun i => ξ i (ω i)) (A j) : ℝ≥0∞) =
        (Measure.sum fun i => ξ i (ω i)) (A j) := by
    rw [ae_all_iff]
    exact fun j => ae_count_cast (hA j) (counting_sum_prm P ξ η hξ (hA j) (hfin j))
  filter_upwards [hc, hg] with ω hcω hgω
  have hpre (n : ℕ) (j : Fin k) :
      ((∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j) : ℕ) : ℝ≥0∞) =
        ∑ i ∈ Finset.range n, (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞) := by
    rw [Nat.cast_sum]
  have hgEq (j : Fin k) :
      (prmCount (Measure.sum fun i => ξ i (ω i)) (A j) : ℝ≥0∞) =
        ∑' i, (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞) := by
    rw [hgω j, Measure.sum_apply _ (hA j)]
    exact tsum_congr fun i => (hcω i j).symm
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
  apply propext
  constructor
  · intro h n j hj
    have hle : (∑ i ∈ Finset.range n, (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞)) ≤
        ∑' i, (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞) := ENNReal.sum_le_tsum _
    have hleN : ((∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j) : ℕ) : ℝ≥0∞) ≤
        (prmCount (Measure.sum fun i => ξ i (ω i)) (A j) : ℝ≥0∞) := by
      rw [hpre, hgEq]
      exact hle
    have hleQ : (prmCount (Measure.sum fun i => ξ i (ω i)) (A j) : ℝ≥0∞) ≤
        (q j : ℝ≥0∞) := by exact_mod_cast h j hj
    exact_mod_cast hleN.trans hleQ
  · intro h j hj
    have hb : (∑' i, (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞)) ≤ (q j : ℝ≥0∞) := by
      apply le_of_tendsto' (ENNReal.tendsto_nat_tsum
        (fun i => (prmCount (ξ i (ω i)) (A j) : ℝ≥0∞)))
      intro n
      rw [← hpre]
      exact_mod_cast h n j hj
    have hleN : (prmCount (Measure.sum fun i => ξ i (ω i)) (A j) : ℝ≥0∞) ≤
        (q j : ℝ≥0∞) := by rw [hgEq]; exact hb
    exact_mod_cast hleN
private lemma tendsto_prefix_prmCount
    (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) (q : ℕ) :
    Tendsto (fun n => Measure.infinitePi P
      ((fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A) ⁻¹' Iic q)) atTop
      (nhds (poissonMeasure ((Measure.sum η A).toNNReal) (Iic q))) := by
  have hfin' := hfin
  rw [Measure.sum_apply _ hA] at hfin'
  have hfi (i : ℕ) : η i A ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hfin'.ne i
  have hs : Summable (fun i => (η i A).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hfin'.ne
  have hr : Tendsto (fun n => ∑ i ∈ Finset.range n, (η i A).toNNReal) atTop
      (nhds ((Measure.sum η A).toNNReal)) := by
    rw [Measure.sum_apply _ hA, ENNReal.tsum_toNNReal_eq hfi]
    exact hs.hasSum.tendsto_sum_nat
  apply ((tendsto_poissonMeasure_Iic q ((Measure.sum η A).toNNReal)).comp hr).congr'
  filter_upwards [] with n
  change poissonMeasure (∑ i ∈ Finset.range n, (η i A).toNNReal) (Iic q) = _
  have hm : Measurable (fun ω : (∀ i, Ω i) =>
      ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A) :=
    Finset.measurable_sum _ (fun i _ => measurable_prmCount_eval P ξ η hξ hA i)
  rw [← map_prmCount_sum_range P ξ η hξ hA hfin n, Measure.map_apply hm measurableSet_Iic]
private lemma map_sum_prm (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {A : Set M} (hA : MeasurableSet A) (hfin : (Measure.sum η) A < ⊤) :
    (Measure.infinitePi P).map (fun ω => prmCount (Measure.sum fun i => ξ i (ω i)) A) =
      poissonMeasure ((Measure.sum η A).toNNReal) := by
  let N : ℕ → (∀ i, Ω i) → ℕ := fun n ω =>
    ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) A
  let G : (∀ i, Ω i) → ℕ := fun ω => prmCount (Measure.sum fun i => ξ i (ω i)) A
  have hm (n : ℕ) : Measurable (N n) := Finset.measurable_sum _ (fun i _ =>
    measurable_prmCount_eval P ξ η hξ hA i)
  have hmG : Measurable G :=
    Measurable.nat_floor (((Measure.measurable_coe hA).comp
      (measurable_sum_prm P ξ η hξ)).ennreal_toNNReal)
  apply Measure.ext_of_Iic
  intro q
  have hae : G ⁻¹' Iic q =ᵐ[Measure.infinitePi P] ⋂ n, N n ⁻¹' Iic q := by
    have h := ae_threshold_sum_prm P ξ η hξ (fun _ : Fin 1 => A) (fun _ => hA)
      (fun _ => hfin) {0} (fun _ => q)
    simpa [G, N] using h
  have hanti : Antitone (fun n => N n ⁻¹' Iic q) := by
    intro a b hab ω hω
    change N b ω ≤ q at hω
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hab)).trans hω
  have hmain := tendsto_measure_iInter_atTop
    (μ := Measure.infinitePi P) (fun n => (hm n measurableSet_Iic).nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  have hcdf := tendsto_prefix_prmCount P ξ η hξ hA hfin q
  rw [Measure.map_apply hmG measurableSet_Iic, measure_congr hae]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def] using hmain) hcdf
private lemma measure_prefix_prm_Iic
    (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {k : ℕ} (A : Fin k → Set M) (hA : ∀ j, MeasurableSet (A j))
    (hfin : ∀ j, (Measure.sum η) (A j) < ⊤)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (J : Finset (Fin k)) (q : Fin k → ℕ) (n : ℕ) :
    Measure.infinitePi P (⋂ j ∈ J,
      (fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j)) ⁻¹' Iic (q j)) =
      ∏ j ∈ J, Measure.infinitePi P
        ((fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j)) ⁻¹' Iic (q j)) := by
  let _ : ∀ i, IsProbabilityMeasure (P i) := inferInstance
  have hmf (i : ℕ) (j : Fin k) := measurable_prmCount_eval P ξ η hξ (hA j) i
  have hm0 (i : ℕ) (j : Fin k) : Measurable (fun x : Ω i => prmCount (ξ i x) (A j)) :=
    Measurable.nat_floor ((Measure.measurable_coe (hA j)).comp
      (hξ i).measurable).ennreal_toNNReal
  have hvec : iIndepFun (fun i ω => fun j => prmCount (ξ i (ω i)) (A j))
      (Measure.infinitePi P) := iIndepFun_infinitePi (P := P) (fun i =>
        measurable_pi_iff.mpr (hm0 i))
  have hfi (i : ℕ) (j : Fin k) : η i (A j) < ⊤ := by
    have h := hfin j
    rw [Measure.sum_apply _ (hA j)] at h
    exact (ENNReal.ne_top_of_tsum_ne_top h.ne i).lt_top
  have hwithin (i : ℕ) : iIndepFun (fun j x => prmCount (ξ i x) (A j)) (P i) :=
    (hξ i).indep k A hA (hfi i) hdisj
  have hwithinProd (i : ℕ) : iIndepFun
      (fun (j : Fin k) (ω : (∀ i, Ω i)) => prmCount (ξ i (ω i)) (A j))
      (Measure.infinitePi P) := by
    let F : Fin k → Ω i → ℕ := fun j x => prmCount (ξ i x) (A j)
    let eval (ω : ∀ i, Ω i) := ω i
    have heval (B : Set (Ω i)) (hB : MeasurableSet B) :
        Measure.infinitePi P (eval ⁻¹' B) = P i B := by
      rw [← Measure.map_apply (measurable_pi_apply i) hB, Measure.infinitePi_map_eval]
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro J E hE
    change Measure.infinitePi P (⋂ j ∈ J, eval ⁻¹' (F j ⁻¹' E j)) = _
    rw [← preimage_iInter₂, heval _ (J.measurableSet_biInter fun j hj => hm0 i j (hE j hj))]
    exact ((hwithin i).measure_inter_preimage_eq_mul J hE).trans
      (Finset.prod_congr rfl fun j hj => (heval _ (hm0 i j (hE j hj))).symm)
  have hpair : iIndepFun (fun (p : ℕ × Fin k) ω =>
      prmCount (ξ p.1 (ω p.1)) (A p.2)) (Measure.infinitePi P) :=
    iIndepFun_uncurry' hmf hvec hwithinProd
  have h := measure_sum_range_Iic (μ := Measure.infinitePi P)
    (fun i j ω => prmCount (ξ i (ω i)) (A j)) hmf hpair J q n
  have hrange (j : Fin k) :
      (fun ω : (∀ i, Ω i) => ∑ i : Fin n, prmCount (ξ i (ω i)) (A j)) =
      (fun ω => ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j)) := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun i => prmCount (ξ i (ω i)) (A j)) n
  simpa only [hrange] using h
private lemma indep_sum_prm (hξ : ∀ i, IsPoissonRandomMeasure (P i) (ξ i) (η i))
    {k : ℕ} (A : Fin k → Set M) (hA : ∀ j, MeasurableSet (A j))
    (hfin : ∀ j, (Measure.sum η) (A j) < ⊤)
    (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    iIndepFun (fun j ω => prmCount (Measure.sum fun i => ξ i (ω i)) (A j))
      (Measure.infinitePi P) := by
  let μ : Measure (∀ i, Ω i) := Measure.infinitePi P
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi P))
  let F (j : Fin k) (ω : ∀ i, Ω i) := prmCount (Measure.sum fun i => ξ i (ω i)) (A j)
  change iIndepFun F μ
  refine indep_of_nat_thresholds F (fun j => Measurable.nat_floor
    (((Measure.measurable_coe (hA j)).comp (measurable_sum_prm P ξ η hξ)).ennreal_toNNReal)) ?_
  intro J q
  let N (n : ℕ) (j : Fin k) (ω : ∀ i, Ω i) :=
    ∑ i ∈ Finset.range n, prmCount (ξ i (ω i)) (A j)
  refine measure_threshold_limit (μ := μ) J (fun j => F j ⁻¹' Iic (q j))
    (fun n j => N n j ⁻¹' Iic (q j)) ?_ ?_ ?_ ?_ ?_
  · exact fun n j => (Finset.measurable_sum (Finset.range n) fun i _ =>
      measurable_prmCount_eval P ξ η hξ (hA j) i) measurableSet_Iic
  · intro j a b hab ω hω
    change N b j ω ≤ q j at hω
    change N a j ω ≤ q j
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono hab)).trans hω
  · intro j
    have hs := ae_threshold_sum_prm P ξ η hξ A hA hfin {j} q
    simpa only [Finset.mem_singleton, iInter_iInter_eq_left] using hs
  · exact ae_threshold_sum_prm P ξ η hξ A hA hfin J q
  · exact measure_prefix_prm_Iic P ξ η hξ A hA hfin hdisj J q
end SuperpositionLaws
private abbrev CutPoint := ℝ≥0 × (ℕ × ℝ)
private abbrev CutSamples := Σ k : ℕ, Fin k → CutPoint
private def appendSamples (a b : CutSamples) : CutSamples := ⟨a.1 + b.1, Fin.append a.2 b.2⟩
private lemma embedding_sample (n : ℕ) : MeasurableEmbedding (Sigma.mk n : _ → CutSamples) := by
  have hinj : Function.Injective (Sigma.mk n : _ → CutSamples) := by
    intro x y he
    cases he
    rfl
  refine ⟨hinj, ?_, ?_⟩
  · exact fun _ hs => MeasurableSpace.measurableSet_iInf.mp hs n
  · intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro k
    change MeasurableSet
      ((Sigma.mk k : _ → CutSamples) ⁻¹' ((Sigma.mk n : _ → CutSamples) '' S))
    by_cases h : k = n
    · subst k
      rwa [hinj.preimage_image]
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (Fin k → CutPoint))) using 1
      exact Set.eq_empty_iff_forall_notMem.mpr
        fun _ ⟨_, _, he⟩ => h (congrArg Sigma.fst he).symm
private lemma measurable_appendSamples : Measurable (fun p : CutSamples × CutSamples =>
    appendSamples p.1 p.2) := by
  intro S hS
  let F (i j : ℕ) (p : (Fin i → CutPoint) × (Fin j → CutPoint)) : CutSamples :=
    ⟨i + j, Fin.append p.1 p.2⟩
  have hF (i j : ℕ) : Measurable (F i j) := (embedding_sample (i + j)).measurable.comp
    (measurable_pi_iff.mpr fun k => Fin.addCases
      (fun l => by
        simpa only [Fin.append_left, Function.comp_def] using
          (measurable_pi_apply l).comp measurable_fst)
      (fun l => by
        simpa only [Fin.append_right, Function.comp_def] using
          (measurable_pi_apply l).comp measurable_snd) k)
  have he : (fun p : CutSamples × CutSamples => appendSamples p.1 p.2) ⁻¹' S =
      ⋃ i : ℕ, ⋃ j : ℕ, Prod.map (Sigma.mk i) (Sigma.mk j) '' (F i j ⁻¹' S) := by
    ext ⟨⟨i, a⟩, ⟨j, b⟩⟩
    simp only [mem_iUnion, mem_preimage]
    refine ⟨fun h => ⟨i, j, (a, b), h, rfl⟩, ?_⟩
    rintro ⟨i', j', w, hw, he⟩
    have hw' : Prod.map (Sigma.mk i') (Sigma.mk j') w ∈
        (fun p : CutSamples × CutSamples => appendSamples p.1 p.2) ⁻¹' S := hw
    rwa [he] at hw'
  rw [he]
  exact .iUnion fun i => .iUnion fun j =>
    ((embedding_sample i).prodMap (embedding_sample j)).measurableSet_image.mpr (hF i j hS)
private lemma block_disjoint : Pairwise (fun i j =>
    Disjoint (stickExhaustionBlock i) (stickExhaustionBlock j)) := by
  intro i j hij
  exact disjoint_left.mpr fun p hi hj => hij
    ((mem_stickExhaustionBlock.mp hi).symm.trans (mem_stickExhaustionBlock.mp hj))
private lemma restrict_sum_blocks (ν : ℕ → Measure CutPoint)
    (hs : ∀ k, (ν k).restrict (stickExhaustionBlock k) = ν k) (k : ℕ) :
    (Measure.sum ν).restrict (stickExhaustionBlock k) = ν k := by
  rw [Measure.restrict_sum _ (measurableSet_stickExhaustionBlock k)]
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_eq_single k, hs k]
  intro i hik
  rw [← hs i, Measure.restrict_restrict (measurableSet_stickExhaustionBlock k),
    (block_disjoint hik.symm).inter_eq, Measure.restrict_empty]
  simp only [Measure.coe_zero, Pi.zero_apply]

/-- Construct one measurable global PRM with independent singleton-stick restrictions. Every
finite prefix has a measurable finite enumeration; all Dirac-sum representations and successive
prefix-filtering permutations hold on one common almost-sure event. The full PRM fields apply to
every measurable finite-intensity set, including sets meeting infinitely many blocks. -/
theorem exists_stickExhaustionPoissonCuts (T : ℝ≥0) (ℓ : ℕ → ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ)))
      (points : ℕ → Ω → Σ k : ℕ, Fin k → ℝ≥0 × (ℕ × ℝ)),
      IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T ℓ) ∧
      iIndepFun (fun k ω => (ξ ω).restrict (stickExhaustionBlock k)) P ∧
      (∀ n, Measurable (points n)) ∧
      (∀ᵐ ω ∂P, ∀ n, (ξ ω).restrict (stickExhaustionPrefix n) =
        ∑ i : Fin (points n ω).1, Measure.dirac ((points n ω).2 i)) ∧
      ∀ᵐ ω ∂P, ∀ n, (List.ofFn (points n ω).2).Perm
        ((List.ofFn (points (n + 1) ω).2).filter fun p => p.2.1 < n) := by
  classical
  let η k := (stickExhaustionIntensity T ℓ).restrict (stickExhaustionBlock k)
  let _ (k : ℕ) : IsFiniteMeasure (η k) := ⟨by
    dsimp only [η]
    rw [Measure.restrict_apply_univ, stickExhaustionIntensity_block]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top⟩
  have hη : Measure.sum η = stickExhaustionIntensity T ℓ := by
    have hu : (⋃ k, stickExhaustionBlock k) = univ := by ext p; simp
    rw [← Measure.restrict_iUnion block_disjoint measurableSet_stickExhaustionBlock,
      hu, Measure.restrict_univ]
  choose Ω mΩ P hP ν samples hm hν hrep using fun k => exists_isPoissonRandomMeasure (η k)
  let _ : ∀ k, IsProbabilityMeasure (P k) := hP
  let ξ (ω : ∀ k, Ω k) := Measure.sum fun k => ν k (ω k)
  have hξ : IsPoissonRandomMeasure (Measure.infinitePi P) ξ (Measure.sum η) :=
    ⟨measurable_sum_prm P ν η hν, fun _ => counting_sum_prm P ν η hν,
      fun _ => map_sum_prm P ν η hν, fun _ => indep_sum_prm P ν η hν⟩
  let points (n : ℕ) (ω : ∀ k, Ω k) : CutSamples := Nat.rec ⟨0, Fin.elim0⟩
    (fun k old => appendSamples old (samples k (ω k))) n
  have hdata : ∀ᵐ ω ∂Measure.infinitePi P, ∀ k,
      ν k (ω k) (stickExhaustionBlock k)ᶜ = 0 ∧
      ν k (ω k) = ∑ i : Fin (samples k (ω k)).1, Measure.dirac ((samples k (ω k)).2 i) := by
    rw [ae_all_iff]
    intro k
    refine ae_infinitePi_eval P (i := k) (p := fun x => ν k x (stickExhaustionBlock k)ᶜ = 0 ∧
      ν k x = ∑ i : Fin (samples k x).1, Measure.dirac ((samples k x).2 i)) ?_
    have hB := (measurableSet_stickExhaustionBlock k).compl
    have hz : η k (stickExhaustionBlock k)ᶜ = 0 := by
      dsimp only [η]
      rw [Measure.restrict_apply hB, compl_inter_self, measure_empty]
    have hzero := lintegral_prm_mass (hν k) hB (by simp [hz])
    rw [hz, ENNReal.toNNReal_zero, ENNReal.coe_zero] at hzero
    exact ((lintegral_eq_zero_iff ((Measure.measurable_coe hB).comp (hν k).measurable)).mp
      hzero).and (hrep k)
  have hb : ∀ᵐ ω ∂Measure.infinitePi P, ∀ k,
      (ξ ω).restrict (stickExhaustionBlock k) = ν k (ω k) := by
    filter_upwards [hdata] with ω hw k
    exact restrict_sum_blocks _
      (fun j => Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hw j).1)) k
  refine ⟨_, inferInstance, Measure.infinitePi P, inferInstance, ξ, points,
    by rw [← hη]; exact hξ, ?_, ?_, ?_, ?_⟩
  · exact (iIndepFun_infinitePi (P := P) (X := ν) fun k => (hν k).measurable).congr
      fun k => hb.mono fun _ hw => (hw k).symm
  · intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      exact measurable_appendSamples.comp (ih.prodMk ((hm n).comp (measurable_pi_apply n)))
  · filter_upwards [hb, hdata] with ω hw hω n
    induction n with
    | zero => simp [points, stickExhaustionPrefix]
    | succ n ih =>
      have hs : stickExhaustionPrefix (n + 1) =
          stickExhaustionPrefix n ∪ stickExhaustionBlock n := by
        ext p; simp [le_iff_lt_or_eq]
      have hd : Disjoint (stickExhaustionPrefix n) (stickExhaustionBlock n) := by
        exact disjoint_left.mpr fun p hp hp' =>
          (Nat.ne_of_lt (mem_stickExhaustionPrefix.mp hp)) (mem_stickExhaustionBlock.mp hp')
      rw [hs, Measure.restrict_union hd (measurableSet_stickExhaustionBlock n), ih, hw n, (hω n).2]
      change _ = ∑ i, Measure.dirac (Fin.append (points n ω).2 (samples n (ω n)).2 i)
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  · filter_upwards [hdata] with ω hw
    have hs (k : ℕ) (p : CutPoint) (hp : p ∈ List.ofFn (samples k (ω k)).2) : p.2.1 = k := by
      have hz := (hw k).1
      rw [(hw k).2, ← List.sum_ofFn, List.ofFn_comp' (samples k (ω k)).2 Measure.dirac,
        list_dirac_mass _ (measurableSet_stickExhaustionBlock k).compl] at hz
      have hz' : listCount (stickExhaustionBlock k)ᶜ (List.ofFn (samples k (ω k)).2) = 0 := by
        exact_mod_cast hz
      by_contra hne
      exact (List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz') p hp) (by simpa using hne)
    have hp (n : ℕ) : ∀ p ∈ List.ofFn (points n ω).2, p.2.1 < n := by
      induction n with
      | zero => simp [points]
      | succ n ih =>
        change ∀ p ∈ List.ofFn (Fin.append (points n ω).2 (samples n (ω n)).2), _
        simp only [List.ofFn_fin_append, List.mem_append]
        exact fun p h => h.elim (fun h => Nat.lt_succ_of_lt (ih p h))
          (fun h => hs n p h ▸ n.lt_succ_self)
    intro n
    change (List.ofFn (points n ω).2).Perm
      ((List.ofFn (Fin.append (points n ω).2 (samples n (ω n)).2)).filter _)
    rw [List.ofFn_fin_append, List.filter_append, List.filter_eq_self.mpr (by simpa using hp n),
      List.filter_eq_nil_iff.mpr (fun p h => by simp [hs n p h]), List.append_nil]

/-- Restrict a global stick-exhaustion PRM to a raw matrix `D` whose first `n` algebraic
`stickLength` values agree with `ℓ`. No distance-matrix hypothesis is needed for this statement;
such a hypothesis belongs to the geometric interpretation. -/
theorem isPoissonRandomMeasure_stickExhaustionPrefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} {ℓ : ℕ → ℝ}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    (hξ : IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T ℓ))
    {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hℓ : ∀ i : Fin n, ℓ i = stickLength D i) :
    IsPoissonRandomMeasure P (fun ω => (ξ ω).restrict (stickExhaustionPrefix n))
      (timeLengthIntensity T D) := by
  simpa only [stickExhaustionIntensity_restrict T ℓ D hℓ] using
    hξ.restrict (measurableSet_stickExhaustionPrefix n)

/-- The total count on a compatible finite prefix has the same Poisson law as the finite-span
construction. -/
theorem map_natCount_stickExhaustionPrefix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0} {ℓ : ℕ → ℝ}
    {ξ : Ω → Measure (ℝ≥0 × (ℕ × ℝ))}
    (hξ : IsPoissonRandomMeasure P ξ (stickExhaustionIntensity T ℓ))
    {n : ℕ} (D : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hℓ : ∀ i : Fin n, ℓ i = stickLength D i) :
    P.map (fun ω => natCount ((ξ ω).restrict (stickExhaustionPrefix n)) univ) =
      poissonMeasure (T * ∑ i : Fin n, (stickLength D i).toNNReal) := by
  have hf : timeLengthIntensity T D univ < ⊤ := by
    rw [timeLengthIntensity_univ]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top)
  have hprm := isPoissonRandomMeasure_stickExhaustionPrefix hξ D hℓ
  have h := hprm.poisson univ MeasurableSet.univ hf
  rw [timeLengthIntensity_univ, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe,
    ENNReal.toNNReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at h
  simpa only [natCount, ENNReal.ofReal, ENNReal.toNNReal_coe] using h

end BGW.Fragmentation
