/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.SubcriticalProgenyEstimates
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Additive generation martingales of reproduction fields

Implementation helpers for the Liu tail of the subcritical deterministic d-ary shared-shift
branching random walk. For a reproduction law `L` and a tilt `r` with unit exponential intensity,
the additive generation sums `W_n = Σ_{|u| = n} exp (r V(u))` of the field started at zero form a
nonnegative martingale for the filtration of the reproductions strictly above generation `n`.
They converge almost surely to their `limUnder` limit, and with deterministic litters of size `d`
the limit satisfies the smoothing fixed-point identity `W = Σ_j exp (r X_j) W^{(j)}` along the root
litter.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux

open BGW.LocallyFinite

/-- The additive generation sum `W_n = Σ_{|u| = n} exp (r V(u))` of a reproduction field started
at zero; empty generations contribute zero. For `r = ρ₋` this is the Liu martingale of the
subcritical d-ary law. -/
def additiveMartingale (r : ℝ) (n : ℕ) (ω : ReproductionField) : ℝ :=
  ∑ u ∈ generation (tree ω) n, Real.exp (r * position 0 ω u)

/-- The totalized `limUnder` limit of `additiveMartingale r`. Outside convergence it is an
unspecified junk value, irrelevant on the almost-sure convergence event. -/
def additiveMartingaleLimit (r : ℝ) (ω : ReproductionField) : ℝ :=
  limUnder atTop fun n => additiveMartingale r n ω

/-! ## Basic identities -/

/-- Additive generation sums are nonnegative. -/
theorem additiveMartingale_nonneg (r : ℝ) (n : ℕ) (ω : ReproductionField) :
    0 ≤ additiveMartingale r n ω :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- The zeroth additive generation sum is one. -/
theorem additiveMartingale_zero (r : ℝ) (ω : ReproductionField) :
    additiveMartingale r 0 ω = 1 := by
  simp [additiveMartingale, generation]

private theorem position_shift (x : ℝ) (ω : ReproductionField) (u : Address) :
    position x ω u = x + position 0 ω u := by
  rw [position_eq_add_sum_increments, position_eq_add_sum_increments 0]
  ring

private theorem sum_generation_succ (ω : ReproductionField) (n : ℕ) (F : Address → ℝ) :
    ∑ u ∈ generation (tree ω) (n + 1), F u = ∑ j ∈ Finset.range (ω []).1,
      ∑ v ∈ generation (tree (subfield ω (j + 1))) n, F ((j + 1) :: v) := by
  classical
  rw [generation, degree_tree, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : 1 ≤ j + 1 ∧ j + 1 ≤ (ω []).1 := by
      simp only [Finset.mem_range] at hj
      omega
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), child_tree_eq ω hj']
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨w, _, he⟩ := Finset.mem_image.mp hv
    exact hij (by simpa using (List.cons.inj he).1.symm)

/-- Root decomposition of the additive generation sums along the root litter. -/
theorem additiveMartingale_succ (r : ℝ) (n : ℕ) (ω : ReproductionField) :
    additiveMartingale r (n + 1) ω = ∑ j ∈ Finset.range (ω []).1,
      Real.exp (r * (ω []).2 j) * additiveMartingale r n (subfield ω (j + 1)) := by
  unfold additiveMartingale
  rw [sum_generation_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [position_cons, add_tsub_cancel_right, zero_add, position_shift ((ω []).2 j), mul_add,
    Real.exp_add]

/-- Every additive generation sum is measurable. -/
theorem measurable_additiveMartingale (r : ℝ) (n : ℕ) :
    Measurable (additiveMartingale r n) := by
  classical
  unfold additiveMartingale
  have hm : Measurable (fun ω : ReproductionField => ∑' u : Address,
      (↑(generation (tree ω) n) : Set Address).indicator
        (fun u => Real.exp (r * position 0 ω u)) u) := by
    apply Measurable.tsum
    intro u
    apply Measurable.indicator
    · exact Real.measurable_exp.comp (measurable_const.mul (measurable_position 0 u))
    · exact (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
        ((measurable_generation n).comp measurable_tree)
  convert hm using 1
  funext ω
  rw [sum_eq_tsum_indicator]

/-- The totalized additive-martingale limit is measurable. -/
theorem measurable_additiveMartingaleLimit (r : ℝ) :
    Measurable (additiveMartingaleLimit r) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.limUnder
  intro n
  exact (measurable_additiveMartingale r n).stronglyMeasurable

/-- The mean of the `n`th additive generation sum is the `n`th power of the exponential
intensity. -/
theorem lintegral_additiveMartingale (L : Measure Reproduction) [IsProbabilityMeasure L]
    (r : ℝ) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (additiveMartingale r n ω) ∂fieldLaw L =
      exponentialIntensity L r ^ n := by
  have h := lintegral_sum_generation_exp L n 0 r
  simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul] at h
  rw [exponentialIntensity, ← h]
  refine lintegral_congr fun ω => ?_
  unfold additiveMartingale
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => (Real.exp_pos _).le)]
  exact (Finset.sum_attach _ _).symm

/-- With unit exponential intensity, every additive generation sum is integrable. -/
private theorem integrable_additiveMartingale (L : Measure Reproduction) [IsProbabilityMeasure L]
    {r : ℝ} (hm : exponentialIntensity L r = 1) (n : ℕ) :
    Integrable (additiveMartingale r n) (fieldLaw L) := by
  refine ⟨(measurable_additiveMartingale r n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => additiveMartingale_nonneg r n ω),
    lintegral_additiveMartingale L r n, hm, one_pow]
  exact ENNReal.one_lt_top

/-! ## Locality -/

private def AgreeBelow (n : ℕ) (ω ω' : ReproductionField) : Prop :=
  ∀ v : Address, v.length < n → ω v = ω' v

private theorem present_iff_of_agree {u : Address} {n : ℕ} {ω ω' : ReproductionField}
    (hag : AgreeBelow n ω ω') (hlen : u.length ≤ n) :
    Present (tree ω) u ↔ Present (tree ω') u := by
  induction u generalizing n ω ω' with
  | nil => exact Iff.rfl
  | cons j u ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hlen; omega⟩
    have h0 : ω [] = ω' [] := hag [] (by simp)
    have hsub : AgreeBelow m (subfield ω j) (subfield ω' j) := fun v hv =>
      hag (j :: v) (by simp only [List.length_cons]; omega)
    have hlen' : u.length ≤ m := by simp only [List.length_cons] at hlen; omega
    rw [present_cons, present_cons, degree_tree, degree_tree]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h2' : j ≤ (ω' []).1 := h0 ▸ h2
      refine ⟨h1, h2', ?_⟩
      rw [child_tree_eq ω ⟨h1, h2⟩] at h3
      rw [child_tree_eq ω' ⟨h1, h2'⟩]
      exact (ih hsub hlen').mp h3
    · rintro ⟨h1, h2, h3⟩
      have h2' : j ≤ (ω []).1 := h0 ▸ h2
      refine ⟨h1, h2', ?_⟩
      rw [child_tree_eq ω' ⟨h1, h2⟩] at h3
      rw [child_tree_eq ω ⟨h1, h2'⟩]
      exact (ih hsub hlen').mpr h3

private theorem position_eq_of_agree {u : Address} {n : ℕ} {ω ω' : ReproductionField} (x : ℝ)
    (hag : AgreeBelow n ω ω') (hlen : u.length ≤ n) : position x ω u = position x ω' u := by
  induction u generalizing n ω ω' x with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only [List.length_cons] at hlen; omega⟩
    have h0 : ω [] = ω' [] := hag [] (by simp)
    have hsub : AgreeBelow m (subfield ω j) (subfield ω' j) := fun v hv =>
      hag (j :: v) (by simp only [List.length_cons]; omega)
    have hlen' : u.length ≤ m := by simp only [List.length_cons] at hlen; omega
    rw [position_cons, position_cons, h0]
    exact ih _ hsub hlen'

private theorem generation_eq_of_agree {n : ℕ} {ω ω' : ReproductionField}
    (hag : AgreeBelow n ω ω') : generation (tree ω) n = generation (tree ω') n := by
  ext u
  rw [mem_generation, mem_generation]
  constructor
  · rintro ⟨hp, hl⟩
    exact ⟨(present_iff_of_agree hag hl.le).mp hp, hl⟩
  · rintro ⟨hp, hl⟩
    exact ⟨(present_iff_of_agree hag hl.le).mpr hp, hl⟩

private theorem additiveMartingale_eq_of_agree (r : ℝ) {n : ℕ} {ω ω' : ReproductionField}
    (hag : AgreeBelow n ω ω') : additiveMartingale r n ω = additiveMartingale r n ω' := by
  unfold additiveMartingale
  rw [generation_eq_of_agree hag]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [position_eq_of_agree 0 hag ((mem_generation _ n u).mp hu).2.le]

/-! ## The filtration of the reproductions above a generation -/

@[instance_reducible]
private def belowSigma (n : ℕ) : MeasurableSpace ReproductionField :=
  ⨆ v ∈ {v : Address | v.length < n},
    MeasurableSpace.comap (fun ω : ReproductionField => ω v) inferInstance

private theorem comap_eval_le_belowSigma {n : ℕ} {v : Address} (hv : v.length < n) :
    MeasurableSpace.comap (fun ω : ReproductionField => ω v) inferInstance ≤ belowSigma n :=
  le_iSup₂ (f := fun (w : Address) (_ : w ∈ {w : Address | w.length < n}) =>
    MeasurableSpace.comap (fun ω : ReproductionField => ω w) inferInstance) v hv

private theorem belowSigma_le (n : ℕ) :
    belowSigma n ≤ (inferInstance : MeasurableSpace ReproductionField) :=
  iSup₂_le fun v _ => (measurable_pi_apply v).comap_le

private theorem belowSigma_mono : Monotone belowSigma := fun _ _ hnm =>
  iSup₂_le fun _ hv => comap_eval_le_belowSigma (lt_of_lt_of_le hv hnm)

private def belowFiltration : Filtration ℕ (inferInstance : MeasurableSpace ReproductionField) :=
  ⟨belowSigma, belowSigma_mono, belowSigma_le⟩

private def cutBelow (n : ℕ) (ω : ReproductionField) : ReproductionField :=
  fun v => if v.length < n then ω v else ((0 : ℕ), fun _ => (0 : ℝ))

private theorem agree_cutBelow (n : ℕ) (ω : ReproductionField) :
    AgreeBelow n ω (cutBelow n ω) :=
  fun v hv => by simp [cutBelow, hv]

private theorem measurable_cutBelow (n : ℕ) :
    @Measurable _ _ (belowSigma n) MeasurableSpace.pi (cutBelow n) := by
  rw [@measurable_pi_iff]
  intro v
  by_cases hv : v.length < n
  · have h : (fun ω : ReproductionField => cutBelow n ω v) = fun ω => ω v := by
      funext ω
      simp [cutBelow, hv]
    rw [h]
    exact Measurable.of_comap_le (comap_eval_le_belowSigma hv)
  · have h : (fun ω : ReproductionField => cutBelow n ω v) =
        fun _ => ((0 : ℕ), fun _ => (0 : ℝ)) := by
      funext ω
      simp [cutBelow, hv]
    rw [h]
    exact measurable_const

private theorem measurable_below_of_local {n : ℕ} {β : Type*} [MeasurableSpace β]
    {φ : ReproductionField → β} (hφ : Measurable φ)
    (hloc : ∀ ω, φ (cutBelow n ω) = φ ω) : Measurable[belowSigma n] φ := by
  have h := hφ.comp (measurable_cutBelow n)
  convert h using 1
  funext ω
  exact (hloc ω).symm

private theorem measurable_below_additiveMartingale (r : ℝ) (n : ℕ) :
    Measurable[belowSigma n] (additiveMartingale r n) :=
  measurable_below_of_local (measurable_additiveMartingale r n) fun ω =>
    (additiveMartingale_eq_of_agree r (agree_cutBelow n ω)).symm

/-! ## Independence of the reproductions at generation `n` -/

private theorem indep_below_eval (L : Measure Reproduction) [IsProbabilityMeasure L] {n : ℕ}
    {u : Address} (hu : u.length = n) :
    Indep (belowSigma n)
      (MeasurableSpace.comap (fun ω : ReproductionField => ω u) inferInstance)
      (fieldLaw L) := by
  have hind : iIndep (fun v : Address =>
      MeasurableSpace.comap (fun ω : ReproductionField => ω v) inferInstance) (fieldLaw L) :=
    (iIndepFun_infinitePi (P := fun _ : Address => L) (X := fun _ r => r)
      (fun _ => measurable_id)).iIndep
  have hdisj : Disjoint {v : Address | v.length < n} {u} := by
    rw [Set.disjoint_singleton_right]
    simp [hu]
  have h := indep_iSup_of_disjoint (fun v => (measurable_pi_apply v).comap_le) hind hdisj
  have hu' : (⨆ v ∈ ({u} : Set Address),
      MeasurableSpace.comap (fun ω : ReproductionField => ω v) inferInstance) =
      MeasurableSpace.comap (fun ω : ReproductionField => ω u) inferInstance := by
    simp
  rw [hu'] at h
  exact h

/-! ## The martingale property -/

private def rootSum (r : ℝ) (ρ : Reproduction) : ℝ :=
  ∑ i : Fin ρ.1, Real.exp (r * ρ.2 i)

private theorem rootSum_nonneg (r : ℝ) (ρ : Reproduction) : 0 ≤ rootSum r ρ :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

private theorem additiveMartingale_succ_eq_last (r : ℝ) (n : ℕ) (ω : ReproductionField) :
    additiveMartingale r (n + 1) ω =
      ∑ u ∈ generation (tree ω) n, Real.exp (r * position 0 ω u) * rootSum r (ω u) := by
  induction n generalizing ω with
  | zero =>
    rw [additiveMartingale_succ]
    simp only [additiveMartingale_zero, mul_one, generation, Finset.sum_singleton, position_nil,
      mul_zero, Real.exp_zero, one_mul, rootSum]
    exact (Fin.sum_univ_eq_sum_range (fun j => Real.exp (r * (ω []).2 j)) _).symm
  | succ n ih =>
    rw [additiveMartingale_succ, sum_generation_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [position_cons, add_tsub_cancel_right, zero_add, position_shift ((ω []).2 j),
      mul_add, Real.exp_add, mul_assoc, subfield]

private theorem lintegral_rootSum (L : Measure Reproduction) [IsProbabilityMeasure L] (r : ℝ) :
    ∫⁻ ρ, ENNReal.ofReal (rootSum r ρ) ∂L = exponentialIntensity L r := by
  rw [exponentialIntensity,
    lintegral_intensity L (g := fun y => ENNReal.ofReal (Real.exp (r * y))) (by fun_prop)]
  refine lintegral_congr fun ρ => ?_
  rw [rootSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]

private theorem measurable_rootSum (r : ℝ) :
    Measurable fun ρ : Reproduction => ENNReal.ofReal (rootSum r ρ) := by
  have h := measurable_activeSum (g := fun y : ℝ => ENNReal.ofReal (Real.exp (r * y)))
    (by fun_prop)
  convert h using 1
  funext ρ
  rw [rootSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => (Real.exp_pos _).le)]

private theorem setLIntegral_additiveMartingale_succ (L : Measure Reproduction)
    [IsProbabilityMeasure L] {r : ℝ} (hm : exponentialIntensity L r = 1) (n : ℕ)
    {s : Set ReproductionField} (hs : MeasurableSet[belowSigma n] s) :
    ∫⁻ ω in s, ENNReal.ofReal (additiveMartingale r (n + 1) ω) ∂fieldLaw L =
      ∫⁻ ω in s, ENNReal.ofReal (additiveMartingale r n ω) ∂fieldLaw L := by
  classical
  have hs' : MeasurableSet s := belowSigma_le n s hs
  set A : Address → ReproductionField → ℝ≥0∞ := fun u ω =>
    (↑(generation (tree ω) n) : Set Address).indicator
      (fun u => ENNReal.ofReal (Real.exp (r * position 0 ω u))) u with hA
  have hgen (u : Address) : MeasurableSet {ω : ReproductionField | u ∈ generation (tree ω) n} :=
    (MeasurableSet.of_discrete (s := {S : Finset Address | u ∈ S})).preimage
      ((measurable_generation n).comp measurable_tree)
  have hAm (u : Address) : Measurable (A u) := by
    simp only [hA]
    apply Measurable.indicator
    · exact (Real.measurable_exp.comp
        (measurable_const.mul (measurable_position 0 u))).ennreal_ofReal
    · exact hgen u
  have hW (ω : ReproductionField) :
      ENNReal.ofReal (additiveMartingale r n ω) = ∑' u, A u ω := by
    simp only [hA]
    rw [additiveMartingale, ENNReal.ofReal_sum_of_nonneg (fun u _ => (Real.exp_pos _).le),
      sum_eq_tsum_indicator]
  have hW1 (ω : ReproductionField) :
      ENNReal.ofReal (additiveMartingale r (n + 1) ω) =
        ∑' u, A u ω * ENNReal.ofReal (rootSum r (ω u)) := by
    rw [additiveMartingale_succ_eq_last, ENNReal.ofReal_sum_of_nonneg
      (fun u _ => mul_nonneg (Real.exp_pos _).le (rootSum_nonneg r _)), sum_eq_tsum_indicator]
    refine tsum_congr fun u => ?_
    by_cases hu : u ∈ (↑(generation (tree ω) n) : Set Address)
    · simp only [hA, indicator_of_mem hu]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    · simp only [hA, indicator_of_notMem hu, zero_mul]
  simp_rw [hW, hW1]
  have hprod (u : Address) : Measurable fun ω : ReproductionField =>
      A u ω * ENNReal.ofReal (rootSum r (ω u)) :=
    (hAm u).mul ((measurable_rootSum r).comp (measurable_pi_apply u))
  have hAm' (u : Address) : Measurable fun ω : ReproductionField => A u ω := hAm u
  rw [lintegral_tsum fun u => (hprod u).aemeasurable,
    lintegral_tsum fun u => (hAm' u).aemeasurable]
  refine tsum_congr fun u => ?_
  by_cases hlen : u.length = n
  · -- independence of the reproduction at `u` from the generations above `n`
    have hAloc : Measurable[belowSigma n] (A u) := by
      refine measurable_below_of_local (hAm u) fun ω => ?_
      have hag := agree_cutBelow n ω
      simp only [hA]
      rw [← generation_eq_of_agree hag]
      by_cases hu : u ∈ (↑(generation (tree ω) n) : Set Address)
      · simp only [indicator_of_mem hu]
        rw [← position_eq_of_agree 0 hag hlen.le]
      · simp only [indicator_of_notMem hu]
    have hB : Measurable[MeasurableSpace.comap (fun ω : ReproductionField => ω u) inferInstance]
        (fun ω : ReproductionField => ENNReal.ofReal (rootSum r (ω u))) :=
      (measurable_rootSum r).comp (Measurable.of_comap_le le_rfl)
    have hBint : ∫⁻ ω, ENNReal.ofReal (rootSum r (ω u)) ∂fieldLaw L = 1 := by
      rw [← lintegral_map (measurable_rootSum r) (measurable_pi_apply u),
        show (fieldLaw L).map (fun ω => ω u) = L from Measure.infinitePi_map_eval _ u,
        lintegral_rootSum, hm]
    have hind := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (belowSigma_le n) (measurable_pi_apply u).comap_le (indep_below_eval L hlen)
      (hAloc.indicator hs) hB
    rw [← lintegral_indicator hs', ← lintegral_indicator hs']
    calc ∫⁻ ω, s.indicator (fun ω => A u ω * ENNReal.ofReal (rootSum r (ω u))) ω ∂fieldLaw L
        = ∫⁻ ω, s.indicator (A u) ω * ENNReal.ofReal (rootSum r (ω u)) ∂fieldLaw L := by
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ s
          · simp only [indicator_of_mem hω]
          · simp only [indicator_of_notMem hω, zero_mul]
      _ = (∫⁻ ω, s.indicator (A u) ω ∂fieldLaw L) *
          ∫⁻ ω, ENNReal.ofReal (rootSum r (ω u)) ∂fieldLaw L := hind
      _ = ∫⁻ ω, s.indicator (A u) ω ∂fieldLaw L := by rw [hBint, mul_one]
  · have hz (ω : ReproductionField) : A u ω = 0 := by
      simp only [hA]
      refine indicator_of_notMem (fun hu => hlen ?_) _
      exact ((mem_generation _ n u).mp hu).2
    simp only [hz, zero_mul, lintegral_zero]

private theorem martingale_additiveMartingale (L : Measure Reproduction) [IsProbabilityMeasure L]
    {r : ℝ} (hm : exponentialIntensity L r = 1) :
    Martingale (fun n => additiveMartingale r n) belowFiltration (fieldLaw L) := by
  refine martingale_of_setIntegral_eq_succ
    (fun n => (measurable_below_additiveMartingale r n).stronglyMeasurable)
    (fun n => integrable_additiveMartingale L hm n) (fun n s hs => ?_)
  have hs' : MeasurableSet s := belowSigma_le n s hs
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => additiveMartingale_nonneg r n ω)
      (measurable_additiveMartingale r n).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω => additiveMartingale_nonneg r (n + 1) ω)
      (measurable_additiveMartingale r (n + 1)).aestronglyMeasurable,
    setLIntegral_additiveMartingale_succ L hm n hs]

/-- With unit exponential intensity, the additive generation sums converge almost surely to their
totalized limit (nonnegative martingale convergence). -/
theorem ae_tendsto_additiveMartingale (L : Measure Reproduction) [IsProbabilityMeasure L]
    {r : ℝ} (hm : exponentialIntensity L r = 1) :
    ∀ᵐ ω ∂fieldLaw L, Tendsto (fun n => additiveMartingale r n ω) atTop
      (𝓝 (additiveMartingaleLimit r ω)) := by
  have hbdd : ∀ n, eLpNorm (additiveMartingale r n) 1 (fieldLaw L) ≤ ((1 : ℝ≥0) : ℝ≥0∞) :=
    fun n => by
      rw [eLpNorm_one_eq_lintegral_enorm (measurable_additiveMartingale r n).aestronglyMeasurable,
        ENNReal.coe_one]
      simp_rw [Real.enorm_eq_ofReal (additiveMartingale_nonneg r n _)]
      rw [lintegral_additiveMartingale L r n, hm, one_pow]
  filter_upwards [(martingale_additiveMartingale L hm).submartingale.ae_tendsto_limitProcess
    hbdd] with ω hω
  rw [additiveMartingaleLimit, hω.limUnder_eq]
  exact hω

-- Copied from the private `SubcriticalProgenyEstimatesAux.ae_forall_count_eq`.
private theorem ae_forall_count_eq (L : Measure Reproduction) [IsProbabilityMeasure L] (d : ℕ)
    (hL : L.map Prod.fst = Measure.dirac d) :
    ∀ᵐ ω ∂fieldLaw L, ∀ u, (ω u).1 = d := by
  rw [ae_all_iff]
  intro u
  have hu : (fieldLaw L).map (fun ω => ω u) = L := Measure.infinitePi_map_eval _ u
  have hmap : (fieldLaw L).map (fun ω => (ω u).1) = Measure.dirac d := by
    rw [show (fun ω : ReproductionField => (ω u).1) = Prod.fst ∘ (fun ω => ω u) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply u), hu, hL]
  have hm : Measurable (fun ω : ReproductionField => (ω u).1) :=
    measurable_fst.comp (measurable_pi_apply u)
  have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
  rw [← ae_map_iff hm.aemeasurable hs, hmap, ae_dirac_iff hs]

/-- Almost every subfield of the root has a convergent additive martingale. -/
theorem ae_tendsto_additiveMartingale_subfield (L : Measure Reproduction)
    [IsProbabilityMeasure L] {r : ℝ} (hm : exponentialIntensity L r = 1) :
    ∀ᵐ ω ∂fieldLaw L, ∀ j : ℕ, Tendsto (fun n => additiveMartingale r n (subfield ω j)) atTop
      (𝓝 (additiveMartingaleLimit r (subfield ω j))) := by
  rw [ae_all_iff]
  intro j
  have h := ae_tendsto_additiveMartingale L hm
  rw [← fieldLaw_map_subfield L j] at h
  exact ae_of_ae_map (measurable_subfield j).aemeasurable h

/-- With deterministic litters of size `d` and unit exponential intensity, the additive
martingale limit satisfies the smoothing fixed-point identity along the root litter. -/
theorem ae_additiveMartingaleLimit_eq_sum (L : Measure Reproduction) [IsProbabilityMeasure L]
    {d : ℕ} (hcount : L.map Prod.fst = Measure.dirac d) {r : ℝ}
    (hm : exponentialIntensity L r = 1) :
    ∀ᵐ ω ∂fieldLaw L, additiveMartingaleLimit r ω = ∑ j ∈ Finset.range d,
      Real.exp (r * (ω []).2 j) * additiveMartingaleLimit r (subfield ω (j + 1)) := by
  filter_upwards [ae_forall_count_eq L d hcount, ae_tendsto_additiveMartingale L hm,
    ae_tendsto_additiveMartingale_subfield L hm] with ω h0 hω hj
  have hlim : Tendsto (fun n => additiveMartingale r (n + 1) ω) atTop
      (𝓝 (∑ j ∈ Finset.range d,
        Real.exp (r * (ω []).2 j) * additiveMartingaleLimit r (subfield ω (j + 1)))) := by
    simp_rw [additiveMartingale_succ, h0 []]
    exact tendsto_finsetSum _ fun j _ => (hj (j + 1)).const_mul _
  exact tendsto_nhds_unique (hω.comp (tendsto_add_atTop_nat 1)) hlim

end BGW.BranchingRandomWalk.SubcriticalFixedStartAHZAux
