/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.FosterMoments
public import BGW.Probability.TimeChange.AbsorbedConvergence
public import BGW.Analysis.RegularVariation.Potter
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Kernel.Basic
import all BGW.Probability.FosterMoments
import all BGW.Probability.TimeChange.AbsorbedConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-!
# Absorption lifetimes under Foster drift

Extended absorption moments, their real-valued laws, and uniform tail and tightness estimates
for canonical chains. Failed entrance remains infinite in the extended theory and has the
conventional real value zero only after applying `ENNReal.toReal`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange

open BGW.Probability BGW.Analysis.RegularVariation

/-- The first entrance into `Iic M`, including time zero, as an extended nonnegative real.
A failed entrance is `⊤`. -/
noncomputable def extendedAbsorptionTime {Ω : Type*} (X : ℕ → Ω → ℕ) (M : ℕ)
    (ω : Ω) : ℝ≥0∞ :=
  ENat.toENNReal (hittingAfter X (Iic M) 0 ω)

/-- Extended absorption time is zero exactly at starts already in `Iic M`. -/
@[simp] theorem extendedAbsorptionTime_eq_zero_iff {Ω : Type*} {X : ℕ → Ω → ℕ} {M : ℕ}
    {ω : Ω} : extendedAbsorptionTime X M ω = 0 ↔ X 0 ω ≤ M := by
  change (ENat.toENNReal (show ℕ∞ from hittingAfter X (Iic M) 0 ω)) = 0 ↔ _
  rw [ENat.toENNReal_eq_zero]
  constructor
  · intro h
    obtain ⟨j, hj, hjmem⟩ := hittingAfter_le_iff.mp h.le
    have hj0 : j = 0 := by simpa using hj.2
    simpa [hj0] using hjmem
  · intro h
    have hle : hittingAfter X (Iic M) 0 ω ≤ (0 : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le 0) h
    exact le_antisymm hle bot_le

/-- Entrance at time zero gives extended absorption time zero. -/
theorem extendedAbsorptionTime_eq_zero_of_mem {Ω : Type*} {X : ℕ → Ω → ℕ} {M : ℕ}
    {ω : Ω} (hmem : X 0 ω ∈ Iic M) : extendedAbsorptionTime X M ω = 0 := by
  exact extendedAbsorptionTime_eq_zero_iff.mpr hmem

/-- The extended absorption time is infinite exactly when every state exceeds `M`. -/
@[simp] theorem extendedAbsorptionTime_eq_top_iff {Ω : Type*} {X : ℕ → Ω → ℕ} {M : ℕ}
    {ω : Ω} : extendedAbsorptionTime X M ω = ⊤ ↔ ∀ j, M < X j ω := by
  change (ENat.toENNReal (show ℕ∞ from hittingAfter X (Iic M) 0 ω)) = ⊤ ↔ _
  rw [ENat.toENNReal_eq_top]
  constructor
  · intro h j
    have h' : hittingAfter X (Iic M) 0 ω = ⊤ := h
    simpa using hittingAfter_eq_top_iff.mp h' j (Nat.zero_le j)
  · intro h
    have h' : hittingAfter X (Iic M) 0 ω = ⊤ := hittingAfter_eq_top_iff.mpr (by
      intro j _
      simpa using h j)
    exact h'

private theorem measurableSet_hittingAfter_le {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (M n : ℕ) :
    MeasurableSet {ω | hittingAfter X (Iic M) 0 ω ≤ (n : WithTop ℕ)} := by
  have heq : {ω | hittingAfter X (Iic M) 0 ω ≤ (n : WithTop ℕ)} =
      ⋃ j ∈ Icc 0 n, X j ⁻¹' Iic M := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_preimage]
    exact hittingAfter_le_iff
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun j _ => hX j measurableSet_Iic

private theorem measurableSet_hittingAfter_lt {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (M n : ℕ) :
    MeasurableSet {ω | hittingAfter X (Iic M) 0 ω < (n : WithTop ℕ)} := by
  have heq : {ω | hittingAfter X (Iic M) 0 ω < (n : WithTop ℕ)} =
      ⋃ j ∈ Ico 0 n, X j ⁻¹' Iic M := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, mem_preimage]
    exact hittingAfter_lt_iff
  rw [heq]
  exact MeasurableSet.biUnion (to_countable _) fun j _ => hX j measurableSet_Iic

private theorem measurable_hittingAfter_nat {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (M : ℕ) :
    Measurable (fun ω => ENat.toENNReal
      (show ℕ∞ from hittingAfter X (Iic M) 0 ω)) := by
  apply Measurable.comp (measurable_of_countable ENat.toENNReal)
  rw [ENat.measurable_iff]
  intro n
  have heq : (fun ω => (show ℕ∞ from hittingAfter X (Iic M) 0 ω)) ⁻¹' {↑n} =
      {ω | hittingAfter X (Iic M) 0 ω ≤ (n : WithTop ℕ)} \
        {ω | hittingAfter X (Iic M) 0 ω < (n : WithTop ℕ)} := by
    ext ω
    change (show ℕ∞ from hittingAfter X (Iic M) 0 ω) = ↑n ↔
      hittingAfter X (Iic M) 0 ω ≤ (n : WithTop ℕ) ∧
        ¬hittingAfter X (Iic M) 0 ω < (n : WithTop ℕ)
    constructor
    · intro h
      have h' : hittingAfter X (Iic M) 0 ω = (n : WithTop ℕ) := h
      rw [h']
      exact ⟨le_rfl, lt_irrefl _⟩
    · rintro ⟨hle, hlt⟩
      have h' : hittingAfter X (Iic M) 0 ω = (n : WithTop ℕ) :=
        le_antisymm hle (le_of_not_gt hlt)
      exact h'
  rw [heq]
  exact (measurableSet_hittingAfter_le X hX M n).diff
    (measurableSet_hittingAfter_lt X hX M n)

/-- Extended absorption time is measurable for a measurable discrete-state process. -/
theorem measurable_extendedAbsorptionTime {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℕ) (hX : ∀ k, Measurable (X k)) (M : ℕ) :
    Measurable (extendedAbsorptionTime X M) := by
  exact measurable_hittingAfter_nat X hX M

/-- A finite positive extended-power moment forces absorption time to be finite almost surely.
-/
theorem ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ} {M : ℕ}
    {β : ℝ} (hmeas : AEMeasurable (extendedAbsorptionTime X M) μ) (hβ : 0 < β)
    (hfin : (∫⁻ ω, extendedAbsorptionTime X M ω ^ β ∂μ) ≠ ⊤) :
    ∀ᵐ ω ∂μ, extendedAbsorptionTime X M ω ≠ ⊤ := by
  filter_upwards [ae_lt_top' (hmeas.pow_const β) hfin] with ω hω htop
  rw [htop, ENNReal.top_rpow_of_pos hβ] at hω
  exact (lt_irrefl ⊤ hω)

/-- With a finite positive extended-power moment, the real power of `ENNReal.toReal` has the
expected Bochner-integral/lintegral conversion. In particular, no failed hit is converted to a
finite real moment on the right-hand side. -/
theorem integral_toReal_extendedAbsorptionTime_rpow
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℕ} {M : ℕ}
    {β : ℝ} (hmeas : AEMeasurable (extendedAbsorptionTime X M) μ) (hβ : 0 < β)
    (hfin : (∫⁻ ω, extendedAbsorptionTime X M ω ^ β ∂μ) ≠ ⊤) :
    (∫ ω, (extendedAbsorptionTime X M ω).toReal ^ β ∂μ) =
      (∫⁻ ω, extendedAbsorptionTime X M ω ^ β ∂μ).toReal := by
  have htop := ae_extendedAbsorptionTime_ne_top_of_lintegral_rpow_ne_top hmeas hβ hfin
  rw [← integral_toReal (hmeas.pow_const β) (htop.mono fun ω h =>
    ENNReal.rpow_lt_top_of_nonneg hβ.le h)]
  apply integral_congr_ae
  filter_upwards with ω
  exact ENNReal.toReal_rpow _ _

/-- The one-step Markov property of the canonical chain, in set-lintegral form. -/
private theorem setLIntegral_chain_succ_eq_kernel {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {i k : ℕ} {s : Set (ℕ → ℕ)}
    (hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s) (f : ℕ → ℝ≥0∞) :
    (∫⁻ ω in s, f (ω (k + 1)) ∂canonicalChainMeasure P i) =
      ∫⁻ ω in s, (∫⁻ z, f z ∂P (ω k)) ∂canonicalChainMeasure P i := by
  rw [Filtration.piLE_eq_comap_frestrictLe, MeasurableSpace.measurableSet_comap] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  let last := fun x : Π _ : Finset.Iic k, ℕ => x ⟨k, by simp⟩
  let g (j : ℕ) := ∫⁻ z, f z ∂P j
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_of_countable _
  let next (ω : ℕ → ℕ) := ω (k + 1)
  have hnext : Measurable next := measurable_pi_apply _
  have hlast : Measurable last := measurable_pi_apply (X := fun _ : Finset.Iic k => ℕ) _
  change (∫⁻ ω in Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k ⁻¹' B, (f ∘ next) ω ∂
      canonicalChainMeasure P i) =
    ∫⁻ ω in Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k ⁻¹' B,
      (g ∘ last) (Preorder.frestrictLe (π := fun _ : ℕ => ℕ) k ω) ∂canonicalChainMeasure P i
  rw [← setLIntegral_map hB (hg.comp hlast)
      (Preorder.measurable_frestrictLe (X := fun _ : ℕ => ℕ) k),
    restrict_canonicalChain i k hB,
    Measure.lintegral_bind (Kernel.aemeasurable _) (hf.comp hnext).aemeasurable]
  apply setLIntegral_congr_fun hB
  intro x _
  change (∫⁻ ω, (f ∘ next) ω ∂
    Kernel.traj (X := fun _ : ℕ => ℕ) (canonicalChainKernel P) k x) = g (last x)
  rw [lintegral_comp hf hnext, ← Kernel.map_apply _ hnext, Kernel.map_traj_succ_self]
  rfl

/-- Under a deterministic kernel, the canonical chain follows the orbit of its start. -/
private theorem ae_canonicalChainMeasure_deterministic {f : ℕ → ℕ} (hf : Measurable f) (i : ℕ) :
    ∀ᵐ ω ∂canonicalChainMeasure (Kernel.deterministic f hf) i, ∀ k, ω k = f^[k] i := by
  rw [ae_all_iff]
  intro k
  induction k with
  | zero => simpa using ae_apply_zero_canonicalChainMeasure (Kernel.deterministic f hf) i
  | succ k ih =>
    let s : Set (ℕ → ℕ) := {ω | ω k = f^[k] i}
    have hs : MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s :=
      (AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable (measurableSet_singleton _)
    have hsm : MeasurableSet s := (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ hs
    let g : ℕ → ℝ≥0∞ := ({f^[k + 1] i}ᶜ : Set ℕ).indicator 1
    have h := setLIntegral_chain_succ_eq_kernel (P := Kernel.deterministic f hf) (i := i) hs g
    have hrhs : (∫⁻ ω in s, (∫⁻ z, g z ∂(Kernel.deterministic f hf) (ω k)) ∂
        canonicalChainMeasure (Kernel.deterministic f hf) i) = 0 := by
      rw [setLIntegral_congr_fun hsm (g := fun _ => 0) (fun ω hω => by
        change ω k = f^[k] i at hω
        simp [g, Kernel.deterministic_apply, hω,
          Function.iterate_succ_apply'])]
      simp
    rw [hrhs] at h
    have hzero := (lintegral_eq_zero_iff (measurable_of_countable g |>.comp
      (measurable_pi_apply (k + 1)))).mp h
    rw [Filter.EventuallyEq, ae_restrict_iff' hsm] at hzero
    filter_upwards [ih, hzero] with ω hωk hω
    have := hω hωk
    simpa [g] using this

/-- The canonical chain of a deterministic one-step kernel `f` started at `i` is the Dirac mass
at the orbit `k ↦ f^[k] i`. -/
theorem canonicalChainMeasure_deterministic {f : ℕ → ℕ} (hf : Measurable f) (i : ℕ) :
    canonicalChainMeasure (Kernel.deterministic f hf) i = Measure.dirac (fun k => f^[k] i) := by
  have h : (id : (ℕ → ℕ) → ℕ → ℕ) =ᵐ[canonicalChainMeasure (Kernel.deterministic f hf) i]
      fun _ => fun k => f^[k] i :=
    (ae_canonicalChainMeasure_deterministic hf i).mono fun ω hω => funext hω
  calc
    _ = (canonicalChainMeasure (Kernel.deterministic f hf) i).map id := Measure.map_id.symm
    _ = _ := by rw [Measure.map_congr h]; simp

/-- Under modulated `a ^ p` drift above `M`, some positive output moment is bounded by a
constant times `a i ^ β`, uniformly in every chain, scale, and start. The constant depends only
on `p`, `β`, and `c`. Positivity above `M` and the drift imply the abstract lower bound `c`.
Absorbed starts have zero left-hand side. -/
theorem exists_absorptionTime_rpow_bound {p β c : ℝ}
    (hpβ : IsFosterExponentPair p β) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Kernel ℕ ℕ} [IsMarkovKernel P] {a : ℕ → ℝ} {M : ℕ},
      (∀ j, 0 ≤ a j) → (∀ j, M < j → 0 < a j) →
      (∀ j, M < j → Integrable (fun k => a k ^ p) (P j)) →
      (∀ j, M < j →
        (∫ k, a k ^ p ∂P j) - a j ^ p ≤ -c * a j ^ (p - 1)) →
      ∀ i : ℕ,
        (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
          canonicalChainMeasure P i) ≤ ENNReal.ofReal (C * a i ^ β) := by
  refine ⟨fosterConstant p β c, fosterConstant_pos hpβ hc, ?_⟩
  intro P _ a M ha0 hapos hint hdrift i
  have hca : ∀ j, M < j → c ≤ a j := by
    intro j hj
    have hpos := hapos j hj
    have hI : 0 ≤ ∫ z, a z ^ p ∂P j := integral_nonneg fun z => Real.rpow_nonneg (ha0 z) p
    have hd := hdrift j hj
    have hpow : a j ^ p = a j * a j ^ (p - 1) := by
      rw [Real.rpow_sub_one hpos.ne']
      field_simp
    have hq : 0 < a j ^ (p - 1) := Real.rpow_pos_of_pos hpos _
    exact le_of_mul_le_mul_right (by rw [← hpow]; linarith) hq
  have hstep : ∀ j, M < j → ENNReal.ofReal (∫ z, a z ^ p ∂P j) +
      ENNReal.ofReal c * ENNReal.ofReal (a j ^ (p - 1)) ≤ ENNReal.ofReal (a j ^ p) := by
    intro j hj
    rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add
      (integral_nonneg fun z => Real.rpow_nonneg (ha0 z) p)
      (mul_nonneg hc.le (Real.rpow_nonneg (ha0 j) _))]
    exact ENNReal.ofReal_le_ofReal (by linarith [hdrift j hj])
  have hbefore {k : ℕ} {ω : ℕ → ℕ}
      (hω : (k : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0 ω) :
      M < ω k :=
    lt_of_not_ge (notMem_of_lt_hittingAfter hω (Nat.zero_le k))
  have hadapted : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ => ℕ))
      (fun k (ω : ℕ → ℕ) => a (ω k)) := fun k =>
    (measurable_of_countable a).stronglyMeasurable.comp_measurable
      (AbsorbedConvergenceAux.stronglyAdapted_chain k).measurable
  have hdrift' : ∀ k s, MeasurableSet[Filtration.piLE (X := fun _ : ℕ => ℕ) k] s →
      s ⊆ {ω | (k : WithTop ℕ) < hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0 ω} →
        (∫⁻ ω in s, ENNReal.ofReal (a (ω (k + 1)) ^ p) ∂canonicalChainMeasure P i) +
            ENNReal.ofReal c * ∫⁻ ω in s, ENNReal.ofReal (a (ω k) ^ (p - 1)) ∂
              canonicalChainMeasure P i ≤
          ∫⁻ ω in s, ENNReal.ofReal (a (ω k) ^ p) ∂canonicalChainMeasure P i := by
    intro k s hs hsub
    have hM := setLIntegral_chain_succ_eq_kernel (P := P) (i := i) hs
      (fun z => ENNReal.ofReal (a z ^ p))
    rw [hM]
    have hsm : MeasurableSet s := (Filtration.piLE (X := fun _ : ℕ => ℕ)).le k _ hs
    have hg : Measurable fun ω : ℕ → ℕ => ∫⁻ z, ENNReal.ofReal (a z ^ p) ∂P (ω k) :=
      (measurable_of_countable fun j => ∫⁻ z, ENNReal.ofReal (a z ^ p) ∂P j).comp
        (measurable_pi_apply k)
    have hF2 : Measurable fun ω : ℕ → ℕ => ENNReal.ofReal (a (ω k) ^ (p - 1)) :=
      (measurable_of_countable fun j => ENNReal.ofReal (a j ^ (p - 1))).comp
        (measurable_pi_apply k)
    rw [← lintegral_const_mul _ hF2, ← lintegral_add_left hg]
    apply setLIntegral_mono' hsm
    intro ω hω
    have hMk := hbefore (hsub hω)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint _ hMk)
      (ae_of_all _ fun z => Real.rpow_nonneg (ha0 z) p)]
    exact hstep _ hMk
  show (∫⁻ ω, ENat.toENNReal (hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0 ω) ^ β ∂
    canonicalChainMeasure P i) ≤ ENNReal.ofReal (fosterConstant p β c * a i ^ β)
  exact lintegral_time_rpow_le_fosterConstant hpβ hc (μ := canonicalChainMeasure P i)
    (ℱ := Filtration.piLE (X := fun _ : ℕ => ℕ)) (X := fun k (ω : ℕ → ℕ) => a (ω k))
    (τ := hittingAfter (fun k (ω : ℕ → ℕ) => ω k) (Iic M) 0) hc hadapted
    AbsorbedConvergenceAux.isStoppingTime_chain_hit (fun _ _ => ha0 _)
    (fun _ _ hω => hca _ (hbefore hω))
    (by
      filter_upwards [ae_apply_zero_canonicalChainMeasure P i] with ω hω
      simp [hω])
    hdrift'

/-- The real-valued absorption-time law under the canonical chain started at `i`. A failed hit
has the junk value zero; clients must assume almost-sure entrance before interpreting zero as
immediate absorption. -/
noncomputable def absorptionTimeLaw (P : Kernel ℕ ℕ) [IsMarkovKernel P] (M i : ℕ) :
    Measure ℝ :=
  (canonicalChainMeasure P i).map
    (fun ω => (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal)

/-- Every real absorption-time law is a probability measure. -/
instance absorptionTimeLaw_isProbabilityMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (M i : ℕ) : IsProbabilityMeasure (absorptionTimeLaw P M i) := by
  unfold absorptionTimeLaw
  infer_instance

/-- The law of absorption time divided by `a n` under the canonical chain started at `i`.
Failed hits and a zero normalizer have junk value zero; a negative normalizer reverses the
order of the rescaled times. -/
noncomputable def rescaledAbsorptionTimeLaw (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (a : ℕ → ℝ) (M i n : ℕ) : Measure ℝ :=
  (absorptionTimeLaw P M i).map (fun x : ℝ => x / a n)

/-- Every rescaled absorption-time law is a probability measure. -/
instance rescaledAbsorptionTimeLaw_isProbabilityMeasure (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (a : ℕ → ℝ) (M i n : ℕ) :
    IsProbabilityMeasure (rescaledAbsorptionTimeLaw P a M i n) := by
  unfold rescaledAbsorptionTimeLaw
  infer_instance

/-- Rescaling the real absorption-time law is mapping it by division by `a n`. -/
theorem rescaledAbsorptionTimeLaw_eq_map (P : Kernel ℕ ℕ) [IsMarkovKernel P]
    (a : ℕ → ℝ) (M i n : ℕ) :
    rescaledAbsorptionTimeLaw P a M i n =
      (absorptionTimeLaw P M i).map (fun x : ℝ => x / a n) := by
  rfl

private theorem measureReal_lt_lintegral_rpow_div {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → ℝ≥0∞} (hT : AEMeasurable T μ) {β R : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (hfin : (∫⁻ ω, T ω ^ β ∂μ) ≠ ⊤) :
    μ.real {ω | ENNReal.ofReal R < T ω} ≤ (∫⁻ ω, T ω ^ β ∂μ).toReal / R ^ β := by
  have hε0 : (ENNReal.ofReal R) ^ β ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hR) ENNReal.ofReal_ne_top).ne'
  have hεtop : (ENNReal.ofReal R) ^ β ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hβ.le ENNReal.ofReal_ne_top
  have hsub : {ω | ENNReal.ofReal R < T ω} ⊆
      {ω | (ENNReal.ofReal R) ^ β ≤ T ω ^ β} := by
    intro ω hω
    exact (ENNReal.rpow_lt_rpow hω hβ).le
  have hμ : μ {ω | ENNReal.ofReal R < T ω} ≤
      (∫⁻ ω, T ω ^ β ∂μ) / (ENNReal.ofReal R) ^ β :=
    (measure_mono hsub).trans (meas_ge_le_lintegral_div (hT.pow_const β) hε0 hεtop)
  rw [measureReal_def]
  calc
    _ ≤ ((∫⁻ ω, T ω ^ β ∂μ) / (ENNReal.ofReal R) ^ β).toReal :=
      ENNReal.toReal_mono (ENNReal.div_ne_top hfin hε0) hμ
    _ = _ := by
      rw [ENNReal.toReal_div, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hR.le]

/-- Small-start absorption tail at threshold `t * a n / 2`. The constant and bound are uniform
in positive `t`, in `0 < η ≤ 1`, in positive `n`, and in `M < i ≤ η n`. The exponent
is `β * (γ - δ)` in the form used for the restart argument of [BertoinKortchemski2016].
-/
theorem smallStart_absorptionTime_tail_bound {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {β C₂ γ δ : ℝ} {M : ℕ}
    (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal (C₂ * a i ^ β))
    (hrv : RegularlyVaryingSeq γ a) (hmono : Monotone a)
    (hpos : ∀ n, 1 ≤ n → 0 < a n) (hδ : 0 < δ) (hδγ : δ < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t η : ℝ) (n i : ℕ),
      0 < t → 0 < η → η ≤ 1 → 1 ≤ n → M < i → (i : ℝ) ≤ η * n →
        (canonicalChainMeasure P i).real
          {ω | ENNReal.ofReal (t * a n / 2) <
            extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω} ≤
          C * t ^ (-β) * η ^ (β * (γ - δ)) := by
  obtain ⟨D, hD, hpotter⟩ := hrv.exists_potter_global hmono hpos
    (le_of_lt (hδγ.trans_le' (le_of_lt hδ))) hδ
  let C := 2 ^ β * (C₂ * D ^ β)
  refine ⟨C, by positivity, fun t η n i ht hη hη1 hn hMi hiη => ?_⟩
  have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hin : i ≤ n := by
    have hnR : (0 : ℝ) < n := by positivity
    have hηn : η * n ≤ n := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hη1 hnR.le
    have hinR : (i : ℝ) ≤ n := hiη.trans hηn
    exact_mod_cast hinR
  have hai : 0 < a i := hpos i hi1
  have han : 0 < a n := hpos n hn
  have hnR : (0 : ℝ) < n := by positivity
  have hiR : (0 : ℝ) < i := by positivity
  let q : ℝ := (i : ℝ) / n
  have hq : 0 < q := div_pos hiR hnR
  have hq1 : q ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hin)
  have hqη : q ≤ η := (div_le_iff₀ hnR).mpr hiη
  have hp := (hpotter i n hi1 hin).2
  have hnia : ((n : ℝ) / i) = q⁻¹ := by
    dsimp [q]
    field_simp
  rw [hnia, Real.inv_rpow hq.le] at hp
  have hratio : a i / a n ≤ D * q ^ (γ - δ) := by
    rw [div_le_iff₀ han]
    have hpow : 0 < q ^ (γ - δ) := Real.rpow_pos_of_pos hq _
    have hp' := mul_le_mul_of_nonneg_right hp hpow.le
    have hcancel : (q ^ (γ - δ))⁻¹ * a i * q ^ (γ - δ) = a i := by
      field_simp
    rw [hcancel] at hp'
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hp'
  have hfin : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
      canonicalChainMeasure P i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmoment i hMi)
  have htail := measureReal_lt_lintegral_rpow_div
    (μ := canonicalChainMeasure P i)
    (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) M).aemeasurable
    hβ (by positivity : 0 < t * a n / 2) hfin
  have hmreal : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
      canonicalChainMeasure P i).toReal ≤ C₂ * a i ^ β := by
    have hnonneg : 0 ≤ C₂ * a i ^ β := by positivity
    rw [← ENNReal.toReal_ofReal hnonneg]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmoment i hMi)
  have hmain : (canonicalChainMeasure P i).real
      {ω | ENNReal.ofReal (t * a n / 2) <
        extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω} ≤
      C₂ * 2 ^ β * t ^ (-β) * (a i / a n) ^ β := by
    calc
      _ ≤ (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
          canonicalChainMeasure P i).toReal / (t * a n / 2) ^ β := htail
      _ ≤ (C₂ * a i ^ β) / (t * a n / 2) ^ β := by gcongr
      _ = C₂ * 2 ^ β * t ^ (-β) * (a i / a n) ^ β := by
        rw [Real.div_rpow (mul_nonneg ht.le han.le) (by norm_num : (0 : ℝ) ≤ 2),
          Real.mul_rpow ht.le han.le, Real.div_rpow hai.le han.le, Real.rpow_neg ht.le]
        field_simp
  calc
    _ ≤ C₂ * 2 ^ β * t ^ (-β) * (a i / a n) ^ β := hmain
    _ ≤ C₂ * 2 ^ β * t ^ (-β) * (D * q ^ (γ - δ)) ^ β := by
      gcongr
    _ = C * t ^ (-β) * q ^ (β * (γ - δ)) := by
      rw [Real.mul_rpow hD.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
        mul_comm (γ - δ) β]
      dsimp [C]
      ring
    _ ≤ C * t ^ (-β) * η ^ (β * (γ - δ)) := by
      gcongr

private theorem isTightMeasureSet_image_finite {ι : Type*} (f : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (f j)] {S : Set ι} (hS : S.Finite) :
    IsTightMeasureSet (f '' S) := by
  induction S, hS using Set.Finite.induction_on with
  | empty =>
      rw [image_empty, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      exact ⟨∅, isCompact_empty, by simp⟩
  | @insert a S ha hS ih =>
      rw [Set.image_insert_eq]
      exact isTightMeasureSet_singleton.union ih

/-- The finitely many unscaled real absorption-time laws with starts in `(K, M]` are tight, and
their extended absorption tails are uniformly small when each start enters `Iic K` almost
surely. The tail conclusion detects failed entrance instead of sending it to real zero. No
moment or drift hypothesis is required. When `M ≤ K`, both quantified start ranges are empty.
-/
theorem finiteStart_absorptionTime_tight {P : Kernel ℕ ℕ} [IsMarkovKernel P] {K M : ℕ}
    (hfin : ∀ j, K < j → j ≤ M →
      ∀ᵐ ω ∂canonicalChainMeasure P j,
        extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K ω ≠ ⊤) :
    IsTightMeasureSet (absorptionTimeLaw P K '' {j | K < j ∧ j ≤ M}) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ j, K < j → j ≤ M →
        (canonicalChainMeasure P j).real
          {ω | (R : ℝ≥0∞) <
            extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K ω} < ε := by
  let S := {j | K < j ∧ j ≤ M}
  have hS : S.Finite := (Set.finite_Iic M).subset fun j hj => hj.2
  constructor
  · exact isTightMeasureSet_image_finite _ hS
  · intro ε hε
    have hlim (j : ℕ) (hj : j ∈ S) : Tendsto
        (fun R : ℕ => (canonicalChainMeasure P j).real
          {ω | (R : ℝ≥0∞) <
            extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K ω}) atTop (𝓝 0) := by
      let T := extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K
      have hT : Measurable T :=
        measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) K
      have hnullTop : (canonicalChainMeasure P j) {ω | T ω = ⊤} = 0 := by
        have h := hfin j hj.1 hj.2
        simpa only [T, not_not] using ae_iff.mp h
      have hinter : (⋂ R : ℕ, {ω | (R : ℝ≥0∞) < T ω}) ⊆ {ω | T ω = ⊤} := by
        intro ω hω
        change T ω = ⊤
        by_contra hne
        obtain ⟨R, hR⟩ := exists_nat_gt (T ω).toReal
        have hTR : T ω < (R : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast]
          apply (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr
          simpa only [ENNReal.toReal_natCast] using hR
        have hRT : (R : ℝ≥0∞) < T ω := Set.mem_iInter.mp hω R
        exact (not_lt_of_ge hRT.le) hTR
      have hnull : (canonicalChainMeasure P j) (⋂ R : ℕ, {ω | (R : ℝ≥0∞) < T ω}) = 0 :=
        measure_mono_null hinter hnullTop
      have hlimE := tendsto_measure_iInter_atTop
        (μ := canonicalChainMeasure P j) (s := fun R : ℕ => {ω | (R : ℝ≥0∞) < T ω})
        (fun R => (hT measurableSet_Ioi).nullMeasurableSet)
        (fun R Q hRQ => by
          intro ω hω
          change (Q : ℝ≥0∞) < T ω at hω
          change (R : ℝ≥0∞) < T ω
          exact (show (R : ℝ≥0∞) ≤ Q by exact_mod_cast hRQ).trans_lt hω)
        ⟨0, measure_ne_top _ _⟩
      rw [hnull] at hlimE
      have hreal := (ENNReal.tendsto_toReal_zero_iff
        (fun R : ℕ => measure_ne_top (canonicalChainMeasure P j) _)).mpr hlimE
      simpa only [Function.comp_def, measureReal_def] using hreal
    have hev : ∀ᶠ R : ℕ in atTop, ∀ j ∈ S,
        (canonicalChainMeasure P j).real
          {ω | (R : ℝ≥0∞) <
            extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) K ω} < ε := by
      apply hS.eventually_all.mpr
      intro j hj
      exact (hlim j hj).eventually (Iio_mem_nhds hε)
    obtain ⟨R, hR⟩ := hev.exists
    exact ⟨R, fun j hKj hjM => hR j ⟨hKj, hjM⟩⟩

/-- The canonical absorption-time laws at starts `n`, normalized by `a n`, form a tight family.
For `M < n`, direct Markov at `i = n` gives the uniform tail bound; no Potter step is needed.
For `n ≤ M`, the law is `Measure.dirac 0`, regardless of the normalizer. -/
theorem rescaledAbsorptionTime_tight {P : Kernel ℕ ℕ} [IsMarkovKernel P]
    {a : ℕ → ℝ} {β C₂ : ℝ} {M : ℕ}
    (hβ : 0 < β) (hC₂ : 0 < C₂)
    (hmoment : ∀ i, M < i →
      (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P i) ≤ ENNReal.ofReal (C₂ * a i ^ β))
    (hpos : ∀ n, M < n → 0 < a n) :
    IsTightMeasureSet (Set.range fun n => rescaledAbsorptionTimeLaw P a M n n) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [hεtop]⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  have hlim : Tendsto (fun B : ℝ => C₂ * B ^ (-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => C₂) atTop (𝓝 C₂)).mul
        (tendsto_rpow_neg_atTop hβ)
  obtain ⟨B, hBl, hB⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (Iio_mem_nhds he))).exists
  refine ⟨Icc (-B) B, isCompact_Icc, ?_⟩
  rintro μ ⟨n, rfl⟩
  by_cases hnM : n ≤ M
  · have hzero : (fun ω => (extendedAbsorptionTime
        (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal) =ᵐ[canonicalChainMeasure P n]
        (fun _ => 0) := by
      filter_upwards [ae_apply_zero_canonicalChainMeasure P n] with ω hω
      have hmem : ω 0 ≤ M := by simpa only [hω] using hnM
      rw [extendedAbsorptionTime_eq_zero_of_mem hmem]
      rfl
    have hlaw : absorptionTimeLaw P M n = Measure.dirac 0 := by
      unfold absorptionTimeLaw
      calc
        _ = (canonicalChainMeasure P n).map (fun _ => 0) := Measure.map_congr hzero
        _ = Measure.dirac 0 := by simp
    change (Measure.map (fun x : ℝ => x / a n) (absorptionTimeLaw P M n))
      (Icc (-B) B)ᶜ ≤ ε
    rw [hlaw, Measure.map_dirac' (by fun_prop) 0]
    simp only [zero_div]
    have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨by linarith, hBl.le⟩
    simp [h0]
  · have hnM' : M < n := Nat.lt_of_not_ge hnM
    have han : 0 < a n := hpos n hnM'
    have hfin : (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P n) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmoment n hnM')
    have htail := measureReal_lt_lintegral_rpow_div
      (μ := canonicalChainMeasure P n)
      (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) M).aemeasurable
      hβ (mul_pos hBl han) hfin
    have hmreal : (∫⁻ ω,
        extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
        canonicalChainMeasure P n).toReal ≤ C₂ * a n ^ β := by
      have hnonneg : 0 ≤ C₂ * a n ^ β := by positivity
      rw [← ENNReal.toReal_ofReal hnonneg]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmoment n hnM')
    have hbound : (canonicalChainMeasure P n).real
        {ω | ENNReal.ofReal (B * a n) <
          extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω} < ε.toReal := by
      calc
        _ ≤ (∫⁻ ω, extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω ^ β ∂
            canonicalChainMeasure P n).toReal / (B * a n) ^ β := htail
        _ ≤ (C₂ * a n ^ β) / (B * a n) ^ β := by gcongr
        _ = C₂ * B ^ (-β) := by
          rw [Real.mul_rpow hBl.le han.le, Real.rpow_neg hBl.le]
          field_simp
        _ < ε.toReal := hB
    have hsub : {ω : ℕ → ℕ | (extendedAbsorptionTime
          (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal / a n ∈ (Icc (-B) B)ᶜ} ⊆
        {ω | ENNReal.ofReal (B * a n) <
          extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω} := by
      intro ω hω
      let T := extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω
      change T.toReal / a n ∈ (Icc (-B) B)ᶜ at hω
      change ENNReal.ofReal (B * a n) < T
      have hx0 : 0 ≤ T.toReal / a n := div_nonneg ENNReal.toReal_nonneg han.le
      have hxgt : B < T.toReal / a n := by
        by_contra! hxle
        exact hω ⟨by linarith, hxle⟩
      have hreal : B * a n < T.toReal := (lt_div_iff₀ han).mp hxgt
      by_cases htop : T = ⊤
      · rw [htop]
        exact ENNReal.ofReal_lt_top
      · exact (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop).mpr hreal
    have hmap : (rescaledAbsorptionTimeLaw P a M n n).real (Icc (-B) B)ᶜ =
        (canonicalChainMeasure P n).real {ω | (extendedAbsorptionTime
          (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal / a n ∈ (Icc (-B) B)ᶜ} := by
      have hT : Measurable (fun ω => (extendedAbsorptionTime
          (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal) :=
        (measurable_extendedAbsorptionTime _ (fun k => measurable_pi_apply k) M).ennreal_toReal
      have hdiv : Measurable (fun x : ℝ => x / a n) := by fun_prop
      rw [measureReal_def, measureReal_def]
      change (((canonicalChainMeasure P n).map
        (fun ω => (extendedAbsorptionTime (fun k (ω : ℕ → ℕ) => ω k) M ω).toReal)).map
          (fun x : ℝ => x / a n) (Icc (-B) B)ᶜ).toReal = _
      rw [Measure.map_apply hdiv measurableSet_Icc.compl,
        Measure.map_apply hT (hdiv measurableSet_Icc.compl)]
      rfl
    have hreal : (rescaledAbsorptionTimeLaw P a M n n).real (Icc (-B) B)ᶜ ≤ ε.toReal := by
      rw [hmap]
      exact (measureReal_mono hsub).trans hbound.le
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← ENNReal.ofReal_toReal hεtop]
    exact ENNReal.ofReal_le_ofReal hreal

end BGW.Probability.TimeChange
