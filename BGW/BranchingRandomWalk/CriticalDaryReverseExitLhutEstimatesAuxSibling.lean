/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.BranchingRandomWalk.LaplaceReverseExitLhut
public import BGW.BranchingRandomWalk.CriticalBinaryReverseExitLhutEstimates
import all BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutEstimatesAuxTransform

/-!
# Conditional sibling moments for the critical `d`-ary positive marked law

Private implementation of `exists_criticalDaryMarkedSiblingWeight_conditional_moment`. Given the
marked increments, P1's prefix joint law makes the active litters and selected directions
independent with the selected-increment sibling kernel. The tilted one-step joint law computes
the transformed row moment through the generation-one spine selection, and P1's finite-horizon
harmonic transform supplies the Doob step of the positive spine.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Classical Topology

namespace BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutSibling

open BGW.LocallyFinite BGW.Probability
open BGW.BranchingRandomWalk.CriticalDaryProgenyEstimatesAux

/-! ## Laws and the sibling weight -/

/-- The critical `d`-ary positive marked law, as in the Lhut home. -/
private abbrev posLaw (d : ℕ) (hd : 2 ≤ d) (x : ℝ) : Measure CriticalMarkedField :=
  positiveMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0)
    (criticalDary_laplaceLaw_killedHarmonic d hd) x

/-- P1's selected-increment sibling kernel at the critical `d`-ary law. -/
private abbrev sibKernel (d : ℕ) (hd : 2 ≤ d) : Kernel ℝ (Reproduction × ℕ) :=
  selectedIncrementSiblingKernel (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq

/-- The zero-start tilted marked law at the critical `d`-ary law. -/
private abbrev tiltedLaw0 (d : ℕ) (hd : 2 ≤ d) : Measure CriticalMarkedField :=
  tiltedMarkedFieldLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)
    (criticalDaryLaw_isCriticalLaw d hd).intensity_eq 0

/-- The sibling weight as a function of a litter and a selected direction. -/
private def siblingWeight (d : ℕ) (p : Reproduction × ℕ) : ℝ≥0∞ :=
  let s := Finset.univ.filter (fun i : Fin p.1.1 => (i : ℕ) + 1 ≠ p.2)
  (∑ i ∈ s, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * active p.1 i))) +
    ((∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (sharedShiftCriticalTilt d * active p.1 i))) ^
      (2 : ℕ)) ^ sharedShiftCriticalTilt d

private theorem siblingWeight_restrict (d : ℕ) (r : Reproduction) (j : ℕ) :
    siblingWeight d (restrictActive r, j) = siblingWeight d (r, j) := by
  unfold siblingWeight
  simp only [active_restrictActive]
  with_unfolding_all rfl

private theorem measurable_siblingWeight (d : ℕ) : Measurable (siblingWeight d) := by
  apply measurable_from_prod_countable_left
  intro j
  apply measurable_from_prod_countable_right
  intro n
  unfold siblingWeight
  dsimp only [Prod.fst, Prod.snd, active]
  let s := Finset.univ.filter (fun i : Fin n => (i : ℕ) + 1 ≠ j)
  have heval (i : Fin n) : Measurable (fun a : ℕ → ℝ =>
      Real.exp (sharedShiftCriticalTilt d * a i)) := by
    have hi : Measurable (fun a : ℕ → ℝ => a i) := measurable_pi_apply (i : ℕ)
    exact (measurable_const.mul hi).exp
  have h₁ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ => ENNReal.measurable_ofReal.comp (heval i)
  have h₂ : Measurable (fun a : ℕ → ℝ =>
      ∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (sharedShiftCriticalTilt d * a (i : ℕ)))) :=
    Finset.measurable_fun_sum _ fun i _ =>
      ENNReal.measurable_ofReal.comp (measurable_const.add (heval i))
  exact h₁.add (ENNReal.continuous_rpow_const.measurable.comp (h₂.pow_const 2))

private theorem tilt_pos (d : ℕ) (hd : 2 ≤ d) : 0 < sharedShiftCriticalTilt d :=
  (criticalDaryLaw_isCriticalLaw d hd).params.rho_pos

private theorem tilt_lt_half (d : ℕ) (hd : 2 ≤ d) : sharedShiftCriticalTilt d < 1 / 2 :=
  (criticalDaryLaw_isCriticalLaw d hd).params.rho_lt_half

/-- The two pointwise AHZ domination clauses. -/
private theorem sibling_dominations (d : ℕ) (hd : 2 ≤ d) (r : Reproduction) (j : ℕ)
    (X L : ℝ) :
    let s := Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ j)
    (∑ i ∈ s, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * active r i))) ≤
        siblingWeight d (r, j) ∧
      (if (∑ i ∈ s, (1 + Real.exp (sharedShiftCriticalTilt d * active r i))) >
          Real.exp (sharedShiftCriticalTilt d * (L - X) / 2) then 1 else 0) ≤
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d ^ 2 * (X - L))) *
          siblingWeight d (r, j) := by
  intro s
  have hρ := tilt_pos d hd
  refine ⟨le_self_add, ?_⟩
  split_ifs with hc
  · set T := ∑ i ∈ s, (1 + Real.exp (sharedShiftCriticalTilt d * active r i)) with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => by positivity
    have hS : (∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (sharedShiftCriticalTilt d * active r i))) =
        ENNReal.ofReal T := by
      rw [hT, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    have hW : ENNReal.ofReal ((T ^ 2) ^ sharedShiftCriticalTilt d) ≤ siblingWeight d (r, j) := by
      refine le_trans ?_ le_add_self
      change _ ≤ ((∑ i ∈ s, ENNReal.ofReal
        (1 + Real.exp (sharedShiftCriticalTilt d * active r i))) ^ (2 : ℕ)) ^
          sharedShiftCriticalTilt d
      rw [hS, ← ENNReal.ofReal_pow hT0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hρ.le]
    have hpow : Real.exp (sharedShiftCriticalTilt d ^ 2 * (L - X)) ≤
        (T ^ 2) ^ sharedShiftCriticalTilt d := by
      have he : Real.exp (sharedShiftCriticalTilt d ^ 2 * (L - X)) =
          (Real.exp (sharedShiftCriticalTilt d * (L - X) / 2) ^ 2) ^ sharedShiftCriticalTilt d := by
        rw [← Real.exp_nat_mul, ← Real.exp_mul]
        congr 1
        push_cast
        ring
      rw [he]
      exact Real.rpow_le_rpow (by positivity)
        (pow_le_pow_left₀ (Real.exp_nonneg _) (le_of_lt hc) 2) hρ.le
    refine le_trans ?_ (mul_le_mul_right hW _)
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    calc (1 : ℝ) = Real.exp (sharedShiftCriticalTilt d ^ 2 * (X - L)) *
          Real.exp (sharedShiftCriticalTilt d ^ 2 * (L - X)) := by
          rw [← Real.exp_add, show sharedShiftCriticalTilt d ^ 2 * (X - L) +
            sharedShiftCriticalTilt d ^ 2 * (L - X) = 0 by ring, Real.exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)
  · exact zero_le

/-! ## The largest active displacement -/

/-- The positive part of the largest active displacement. -/
private def cap (r : Reproduction) : ℝ :=
  (((Finset.range r.1).sup fun i => (r.2 i).toNNReal : ℝ≥0) : ℝ)

private theorem cap_nonneg (r : Reproduction) : 0 ≤ cap r := NNReal.coe_nonneg _

private theorem le_cap {r : Reproduction} {i : ℕ} (hi : i < r.1) : r.2 i ≤ cap r := by
  unfold cap
  refine (Real.le_coe_toNNReal (r.2 i)).trans ?_
  exact_mod_cast Finset.le_sup (f := fun i => (r.2 i).toNNReal) (Finset.mem_range.mpr hi)

private theorem exp_cap_le {q : ℝ} (r : Reproduction) :
    Real.exp (q * cap r) ≤ 1 + ∑ i : Fin r.1, Real.exp (q * r.2 i) := by
  have hsum : 0 ≤ ∑ i : Fin r.1, Real.exp (q * r.2 i) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos r.1 with h0 | hpos
  · have hc : cap r = 0 := by simp [cap, h0]
    rw [hc, mul_zero, Real.exp_zero]
    linarith
  · obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup (Finset.range r.1)
      (Finset.nonempty_range_iff.mpr hpos.ne') (fun i => (r.2 i).toNNReal)
    have hc : cap r = max (r.2 i) 0 := by
      simp only [cap, heq, Real.coe_toNNReal']
    rw [hc]
    rcases le_total (r.2 i) 0 with h | h
    · rw [max_eq_right h, mul_zero, Real.exp_zero]
      linarith
    · rw [max_eq_left h]
      have hle := Finset.single_le_sum (f := fun j : Fin r.1 => Real.exp (q * r.2 j))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_univ ⟨i, Finset.mem_range.mp hi⟩)
      simp only at hle
      linarith

private theorem siblingWeight_le (d : ℕ) (hd : 2 ≤ d) (r : Reproduction) (j : ℕ) :
    siblingWeight d (r, j) ≤ ENNReal.ofReal ((1 + r.1 + 4 * r.1 ^ 2) *
      Real.exp ((2 * sharedShiftCriticalTilt d) * cap r)) := by
  have hρ := tilt_pos d hd
  have hρ₁ : sharedShiftCriticalTilt d < 1 := by linarith [tilt_lt_half d hd]
  have hu : 1 ≤ Real.exp (sharedShiftCriticalTilt d * cap r) :=
    Real.one_le_exp (mul_nonneg hρ.le (cap_nonneg r))
  have hu₀ : 0 ≤ Real.exp (sharedShiftCriticalTilt d * cap r) := Real.exp_nonneg _
  have hn : (0 : ℝ) ≤ r.1 := Nat.cast_nonneg _
  let s := Finset.univ.filter (fun i : Fin r.1 => (i : ℕ) + 1 ≠ j)
  have hc : (s.card : ℝ) ≤ r.1 := by
    have h := Finset.card_le_univ s
    simp only [Fintype.card_fin] at h
    exact_mod_cast h
  have hterm (i : Fin r.1) : Real.exp (sharedShiftCriticalTilt d * active r i) ≤
      Real.exp (sharedShiftCriticalTilt d * cap r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_cap i.isLt) hρ.le)
  have hs₁ : (∑ i ∈ s, ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * active r i))) ≤
      ENNReal.ofReal (r.1 * Real.exp (sharedShiftCriticalTilt d * cap r)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (sharedShiftCriticalTilt d * cap r) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ = s.card * Real.exp (sharedShiftCriticalTilt d * cap r) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hu₀
  have hs₂ : (∑ i ∈ s, ENNReal.ofReal (1 + Real.exp (sharedShiftCriticalTilt d * active r i))) ≤
      ENNReal.ofReal (2 * r.1 * Real.exp (sharedShiftCriticalTilt d * cap r)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ _i ∈ s, (2 * Real.exp (sharedShiftCriticalTilt d * cap r)) :=
        Finset.sum_le_sum fun i _ => by linarith [hterm i]
      _ = s.card * (2 * Real.exp (sharedShiftCriticalTilt d * cap r)) := by simp
      _ ≤ _ := by nlinarith
  have hpow (X : ℝ≥0∞) : X ^ sharedShiftCriticalTilt d ≤ 1 + X := by
    rcases le_total X 1 with h | h
    · exact (ENNReal.rpow_le_one h hρ.le).trans le_self_add
    · calc
        X ^ sharedShiftCriticalTilt d ≤ X ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le h hρ₁.le
        _ = X := ENNReal.rpow_one X
        _ ≤ 1 + X := le_add_self
  change _ + (_ ^ (2 : ℕ)) ^ sharedShiftCriticalTilt d ≤ _
  calc
    _ ≤ ENNReal.ofReal (r.1 * Real.exp (sharedShiftCriticalTilt d * cap r)) +
        (1 + ENNReal.ofReal (2 * r.1 * Real.exp (sharedShiftCriticalTilt d * cap r)) ^ (2 : ℕ)) :=
      add_le_add hs₁ ((hpow _).trans (add_le_add le_rfl (pow_le_pow_left' hs₂ 2)))
    _ = ENNReal.ofReal (r.1 * Real.exp (sharedShiftCriticalTilt d * cap r) +
        (1 + (2 * r.1 * Real.exp (sharedShiftCriticalTilt d * cap r)) ^ 2)) := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show 2 * sharedShiftCriticalTilt d * cap r =
        sharedShiftCriticalTilt d * cap r + sharedShiftCriticalTilt d * cap r by ring,
        Real.exp_add]
      nlinarith [mul_nonneg hn (mul_nonneg hu₀ (sub_nonneg.mpr hu)),
        mul_nonneg hu₀ (sub_nonneg.mpr hu), mul_nonneg (mul_nonneg hn hn) hu₀]

/-! ## Measurability -/

section Measurability

private local instance addressMeasurableSpace : MeasurableSpace Address := ⊤
private local instance : MeasurableSingletonClass Address := ⟨fun _ => trivial⟩

private theorem measurable_spineAddress (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => criticalSpineAddress m.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
      have happ : Measurable (fun p : Address × ℕ => p.1 ++ [p.2]) := measurable_of_countable _
      exact happ.comp (ih.prodMk ((measurable_pi_apply n).comp measurable_snd))

private theorem measurable_spineReproduction (n : ℕ) :
    Measurable (fun m : CriticalMarkedField => m.1 (criticalSpineAddress m.2 n)) := by
  have hjoint : Measurable (fun p : Address × CriticalMarkedField => p.2.1 p.1) :=
    measurable_from_prod_countable_right fun u => (measurable_pi_apply u).comp measurable_fst
  exact hjoint.comp ((measurable_spineAddress n).prodMk measurable_id)

end Measurability

private theorem measurable_history (x : ℝ) (n : ℕ) :
    Measurable (criticalMarkedHistory x n) := by
  unfold criticalMarkedHistory
  refine Measurable.prodMk ?_ ?_
  · exact Measurable.of_eval fun i =>
      (measurable_pi_apply (i : ℕ)).comp (LhutTransform.measurable_markedIncrements x)
  · exact Measurable.of_eval fun i =>
      (measurable_restrictActive.comp (measurable_spineReproduction i)).prodMk
        ((measurable_pi_apply (i : ℕ)).comp measurable_snd)

private theorem measurable_measure_pi_param {α ι : Type} [MeasurableSpace α] [Fintype ι]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.pi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
    isPiSystem_pi
  rintro s ⟨t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (Set.mem_univ i)
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (hμ i)

private theorem measurable_infinitePi_param {α ι : Type} [MeasurableSpace α]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : α → ∀ i, Measure (X i))
    [∀ a i, IsProbabilityMeasure (μ a i)] (hμ : ∀ i, Measurable fun a => μ a i) :
    Measurable (fun a => Measure.infinitePi (μ a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  intro s hs
  rw [measurableCylinders.eq_cylinder hs]
  simp_rw [Measure.infinitePi_cylinder _ (measurableCylinders.measurableSet hs)]
  exact Measure.measurable_measure.1
    (measurable_measure_pi_param (fun a (i : measurableCylinders.finset hs) => μ a i)
      (fun i => hμ i)) _ (measurableCylinders.measurableSet hs)

private theorem measurable_map_section {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (κ : Kernel α β) [IsSFiniteKernel κ] {T : α × β → γ}
    (hT : Measurable T) : Measurable (fun a => (κ a).map (fun b => T (a, b))) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have happly (a : α) : (κ a).map (fun b => T (a, b)) B = κ a (Prod.mk a ⁻¹' (T ⁻¹' B)) :=
    Measure.map_apply (hT.comp measurable_prodMk_left) hB
  simp_rw [happly]
  exact Kernel.measurable_kernel_prodMk_left (hT hB)

/-! ## Products along a finite prefix -/

private theorem lintegral_infinitePi_snoc {β : Type} [MeasurableSpace β] (κ : Kernel ℝ β)
    [IsMarkovKernel κ] {k : ℕ} (D : Fin (k + 1) → ℝ) {f : (Fin k → β) → ℝ≥0∞}
    {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ a, f (fun i => a i.castSucc) * g (a (Fin.last k))
        ∂Measure.infinitePi (fun i => κ (D i)) =
      (∫⁻ a, f a ∂Measure.infinitePi (fun i : Fin k => κ (D i.castSucc))) *
        ∫⁻ b, g b ∂κ (D (Fin.last k)) := by
  rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
  have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (k + 1) => κ (D i)) (Fin.last k)
  have hfun : (fun a : Fin (k + 1) → β => f (fun i => a i.castSucc) * g (a (Fin.last k))) =
      fun a => (fun p : β × (Fin k → β) => g p.1 * f p.2)
        (MeasurableEquiv.piFinSuccAbove (fun _ => β) (Fin.last k) a) := by
    funext a
    change _ = g (a (Fin.last k)) * f (fun j => a ((Fin.last k).succAbove j))
    rw [Fin.succAbove_last, mul_comm]
  rw [hfun, hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun p : β × (Fin k → β) => g p.1 * f p.2),
    lintegral_prod_mul hg.aemeasurable hf.aemeasurable, mul_comm]
  simp only [Fin.succAbove_last]

/-! ## The root litter mark under the zero-start tilted law -/

/-- The exponential weight of selecting child `j` of a root litter. -/
private def rootWeight (d j : ℕ) (r : Reproduction) : ℝ≥0∞ :=
  if 1 ≤ j ∧ j ≤ r.1 then ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * r.2 (j - 1)))
  else 0

private theorem measurable_rootWeight (d j : ℕ) : Measurable (rootWeight d j) := by
  unfold rootWeight
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (MeasurableSet.of_discrete (s := {n : ℕ | 1 ≤ j ∧ j ≤ n})).preimage measurable_fst
  · exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_pi_apply (j - 1)).comp measurable_snd)).exp)

private theorem tiltedVertexWeight_one (d : ℕ) (ω : ReproductionField) (j : ℕ) :
    tiltedVertexWeight (sharedShiftCriticalTilt d) 0 1 ω [j] = rootWeight d j (ω []) := by
  have hp : ([j].length = 1 ∧ Present (tree ω) [j]) ↔ (1 ≤ j ∧ j ≤ (ω []).1) := by
    simp [degree_tree]
  unfold tiltedVertexWeight rootWeight
  by_cases h : 1 ≤ j ∧ j ≤ (ω []).1
  · rw [ite_eq_left (hp.mpr h), ite_eq_left h]
    simp [position_cons]
  · rw [ite_eq_right (fun h' => h (hp.mp h')), ite_eq_right h]

private theorem measurableSet_root_gen {S : Set Reproduction} (hS : MeasurableSet S) :
    MeasurableSet[criticalGenerationMeasurableSpace 1]
      {ω : ReproductionField | restrictActive (ω []) ∈ S} := by
  unfold criticalGenerationMeasurableSpace
  refine ⟨{f | f [] ∈ Sum.inl '' S}, (measurable_pi_apply ([] : Address)) hS.inl_image, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, criticalGenerationRestriction]
  rw [ite_eq_left (by simp)]
  exact Sum.inl_injective.mem_set_image

private theorem tiltedLaw0_slice (d : ℕ) (hd : 2 ≤ d) (j : ℕ) {S : Set Reproduction}
    (hS : MeasurableSet S) :
    tiltedLaw0 d hd {m | restrictActive (m.1 []) ∈ S ∧ m.2 0 = j} =
      ∫⁻ r in restrictActive ⁻¹' S, rootWeight d j r ∂sharedShiftCriticalDaryLaw d hd := by
  have hset : {m : CriticalMarkedField | restrictActive (m.1 []) ∈ S ∧ m.2 0 = j} =
      {m | m.1 ∈ {ω : ReproductionField | restrictActive (ω []) ∈ S} ∧
        criticalSpineAddress m.2 1 = [j]} := by
    ext m
    simp [criticalSpineAddress]
  rw [hset, tiltedMarkedFieldLaw_generation_spine_selection _ _ _ 0 1 [j] _
    (measurableSet_root_gen hS)]
  simp_rw [tiltedVertexWeight_one]
  have hmap := setLIntegral_map (μ := fieldLaw (sharedShiftCriticalDaryLaw d hd))
    (hS.preimage measurable_restrictActive) (measurable_rootWeight d j)
    (measurable_pi_apply ([] : Address))
  rw [fieldLaw_map_root] at hmap
  exact hmap.symm

private theorem measurable_rootLitterMark : Measurable criticalRootLitterMark :=
  (measurable_restrictActive.comp ((measurable_pi_apply ([] : Address)).comp measurable_fst)).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)

private theorem tiltedLaw0_map_mark (d : ℕ) (hd : 2 ≤ d) :
    (tiltedLaw0 d hd).map criticalRootLitterMark =
      Measure.sum (fun j : ℕ =>
        ((sharedShiftCriticalDaryLaw d hd).withDensity (rootWeight d j)).map
          (fun r => (restrictActive r, j))) := by
  ext E hE
  rw [Measure.map_apply measurable_rootLitterMark hE, Measure.sum_apply _ hE]
  let piece : ℕ → Set CriticalMarkedField := fun j =>
    {m | restrictActive (m.1 []) ∈ (fun r => (r, j)) ⁻¹' E ∧ m.2 0 = j}
  have hpiece (j : ℕ) : MeasurableSet (piece j) :=
    ((measurable_prodMk_right hE).preimage
      (measurable_restrictActive.comp ((measurable_pi_apply ([] : Address)).comp
        measurable_fst))).inter
      ((measurableSet_singleton j).preimage ((measurable_pi_apply 0).comp measurable_snd))
  have hdisj : Pairwise (Function.onFun Disjoint piece) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun m hi hj => hij (hi.2.symm.trans hj.2)
  have hU : criticalRootLitterMark ⁻¹' E = ⋃ j : ℕ, piece j := by
    ext m
    simp only [Set.mem_preimage, Set.mem_iUnion, piece, Set.mem_ofPred_eq,
      criticalRootLitterMark]
    constructor
    · intro h
      exact ⟨m.2 0, h, rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact h
  rw [hU, measure_iUnion hdisj hpiece]
  congr 1
  funext j
  have hgj : Measurable (fun r : Reproduction => (restrictActive r, j)) :=
    measurable_restrictActive.prodMk measurable_const
  change tiltedLaw0 d hd {m | restrictActive (m.1 []) ∈ (fun r => (r, j)) ⁻¹' E ∧ m.2 0 = j} = _
  rw [tiltedLaw0_slice d hd j (measurable_prodMk_right hE), Measure.map_apply hgj hE,
    withDensity_apply _ (hgj hE)]
  rfl

private theorem lintegral_tiltedLaw0_mark (d : ℕ) (hd : 2 ≤ d)
    {F : Reproduction × ℕ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ m, F (criticalRootLitterMark m) ∂tiltedLaw0 d hd =
      ∫⁻ r, ∑' j : ℕ, rootWeight d j r * F (restrictActive r, j)
        ∂sharedShiftCriticalDaryLaw d hd := by
  have hgj (j : ℕ) : Measurable (fun r : Reproduction => (restrictActive r, j)) :=
    measurable_restrictActive.prodMk measurable_const
  have hFg (j : ℕ) : Measurable (fun r : Reproduction => F (restrictActive r, j)) :=
    hF.comp (hgj j)
  have hfj (j : ℕ) :
      Measurable (fun r : Reproduction => rootWeight d j r * F (restrictActive r, j)) :=
    (measurable_rootWeight d j).mul (hFg j)
  rw [← lintegral_map hF measurable_rootLitterMark, tiltedLaw0_map_mark,
    lintegral_sum_measure, lintegral_tsum (fun j => (hfj j).aemeasurable)]
  congr 1
  funext j
  rw [lintegral_map hF (hgj j),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_rootWeight d j) (hFg j)]
  rfl

/-! ## The transformed row moment -/

/-- The integrand dominating the transformed sibling moment on a valid root mark. -/
private def boundFn (d : ℕ) (δ : ℝ) (p : Reproduction × ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * max 0 (p.1.2 (p.2 - 1))) *
    siblingWeight d p ^ δ

private theorem measurable_boundFn (d : ℕ) (δ : ℝ) : Measurable (boundFn d δ) := by
  have hsel : Measurable (fun p : Reproduction × ℕ => p.1.2 (p.2 - 1)) :=
    measurable_from_prod_countable_left fun j => (measurable_pi_apply (j - 1)).comp measurable_snd
  exact (ENNReal.measurable_ofReal.comp
    (measurable_const.add (measurable_const.mul (measurable_const.max hsel)))).mul
    ((measurable_siblingWeight d).pow_const δ)

private theorem weight_shift_le (d : ℕ) (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y) (z : ℝ) :
    ENNReal.ofReal (if 0 ≤ y + z then 1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0) ≤
      ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * y) *
        ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * max 0 z) := by
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by linarith [tilt_lt_half d hd]
  have hm0 := le_max_left 0 z
  have hmz := le_max_right 0 z
  have h1 : 0 ≤ 1 + (1 - sharedShiftCriticalTilt d) * y := by nlinarith
  have h2 : 0 ≤ 1 + (1 - sharedShiftCriticalTilt d) * max 0 z := by nlinarith
  rw [← ENNReal.ofReal_mul h1]
  apply ENNReal.ofReal_le_ofReal
  split_ifs with h
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hmz), mul_nonneg (mul_nonneg ha.le hy)
      (mul_nonneg ha.le hm0)]
  · exact mul_nonneg h1 h2

private theorem root_term_le (d : ℕ) (hd : 2 ≤ d) {δ ε : ℝ} (hε : 0 < ε)
    (hδ : δ = ε / (2 * sharedShiftCriticalTilt d)) {r : Reproduction} (hr : r.1 = d) (j : ℕ) :
    rootWeight d j r * boundFn d δ (restrictActive r, j) ≤
      if j ∈ Finset.Icc 1 d then
        ENNReal.ofReal ((1 + d + 4 * d ^ 2 : ℝ) ^ δ * (1 + (1 - sharedShiftCriticalTilt d) / ε) *
          Real.exp ((sharedShiftCriticalTilt d + 2 * ε) * cap r))
      else 0 := by
  have hρ := tilt_pos d hd
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by linarith [tilt_lt_half d hd]
  by_cases hj : j ∈ Finset.Icc 1 d
  · rw [ite_eq_left hj]
    have hj' : 1 ≤ j ∧ j ≤ r.1 := by rw [hr]; exact Finset.mem_Icc.mp hj
    have hlt : j - 1 < r.1 := by have := hj'.1; have := hj'.2; omega
    have hz : r.2 (j - 1) ≤ cap r := le_cap hlt
    have hc0 := cap_nonneg r
    have hδ0 : 0 ≤ δ := by rw [hδ]; exact (div_pos hε (mul_pos two_pos hρ)).le
    unfold boundFn
    dsimp only
    rw [rootWeight, ite_eq_left hj', restrictActive_displacement, ite_eq_left hlt,
      siblingWeight_restrict]
    have hsw : siblingWeight d (r, j) ^ δ ≤
        ENNReal.ofReal ((1 + d + 4 * d ^ 2 : ℝ) ^ δ * Real.exp (ε * cap r)) := by
      refine (ENNReal.rpow_le_rpow (siblingWeight_le d hd r j) hδ0).trans_eq ?_
      rw [hr, ENNReal.ofReal_rpow_of_nonneg (by positivity) hδ0,
        Real.mul_rpow (by positivity) (Real.exp_nonneg _), ← Real.exp_mul]
      rw [show 2 * sharedShiftCriticalTilt d * cap r * δ = ε * cap r by
        rw [hδ, mul_div_assoc', div_eq_iff (mul_pos two_pos hρ).ne']
        ring]
    have he1 : ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * r.2 (j - 1))) ≤
        ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * cap r)) :=
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hρ.le))
    have he2 : ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * max 0 (r.2 (j - 1))) ≤
        ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * cap r) :=
      ENNReal.ofReal_le_ofReal (by nlinarith [max_le hc0 hz])
    have hkey : 1 + (1 - sharedShiftCriticalTilt d) * cap r ≤
        (1 + (1 - sharedShiftCriticalTilt d) / ε) * Real.exp (ε * cap r) := by
      have hk : 0 ≤ (1 - sharedShiftCriticalTilt d) / ε := div_nonneg ha.le hε.le
      have hac : (1 - sharedShiftCriticalTilt d) * cap r =
          (1 - sharedShiftCriticalTilt d) / ε * (ε * cap r) := by
        rw [div_mul_eq_mul_div, eq_div_iff hε.ne']
        ring
      have hexp := Real.add_one_le_exp (ε * cap r)
      have hexp1 : 1 ≤ Real.exp (ε * cap r) := Real.one_le_exp (by positivity)
      rw [hac]
      nlinarith [mul_le_mul_of_nonneg_left (show ε * cap r ≤ Real.exp (ε * cap r) by linarith) hk]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * cap r)) *
          (ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * cap r) *
            ENNReal.ofReal ((1 + d + 4 * d ^ 2 : ℝ) ^ δ * Real.exp (ε * cap r))) :=
        mul_le_mul' he1 (mul_le_mul' he2 hsw)
      _ = ENNReal.ofReal (Real.exp (sharedShiftCriticalTilt d * cap r) *
          ((1 + (1 - sharedShiftCriticalTilt d) * cap r) *
            ((1 + d + 4 * d ^ 2 : ℝ) ^ δ * Real.exp (ε * cap r)))) := by
        rw [← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [show (sharedShiftCriticalTilt d + 2 * ε) * cap r =
          sharedShiftCriticalTilt d * cap r + ε * cap r + ε * cap r by ring,
          Real.exp_add, Real.exp_add]
        have hB : 0 ≤ (1 + d + 4 * d ^ 2 : ℝ) ^ δ := by positivity
        calc
          _ = (Real.exp (sharedShiftCriticalTilt d * cap r) * (1 + d + 4 * d ^ 2 : ℝ) ^ δ *
                Real.exp (ε * cap r)) * (1 + (1 - sharedShiftCriticalTilt d) * cap r) := by ring
          _ ≤ (Real.exp (sharedShiftCriticalTilt d * cap r) * (1 + d + 4 * d ^ 2 : ℝ) ^ δ *
                Real.exp (ε * cap r)) *
                ((1 + (1 - sharedShiftCriticalTilt d) / ε) * Real.exp (ε * cap r)) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
          _ = _ := by ring
  · rw [ite_eq_right hj]
    have hw : rootWeight d j r = 0 := by
      rw [rootWeight, ite_eq_right]
      rw [hr]
      intro h
      exact hj (Finset.mem_Icc.mpr h)
    rw [hw, zero_mul]

/-- The transformed sibling moment of one positive step is uniformly bounded. -/
private theorem row_bound (d : ℕ) (hd : 2 ≤ d) : ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
    ∀ y : ℝ, 0 ≤ y →
      (∫⁻ z, ENNReal.ofReal
          (if 0 ≤ y + z then 1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0) *
        ∫⁻ p, siblingWeight d p ^ δ ∂sibKernel d hd z
        ∂tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)) ≤
        C * ENNReal.ofReal (if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) := by
  obtain ⟨δ₀, hδ₀, M, hM⟩ := criticalDary_exponentialMoment_bounded d hd
  have hρ := tilt_pos d hd
  have ha : 0 < 1 - sharedShiftCriticalTilt d := by linarith [tilt_lt_half d hd]
  have : IsMarkovKernel (sibKernel d hd) := selectedIncrementSiblingKernel_isMarkov _ _ _
  have : IsProbabilityMeasure (tiltedLaw0 d hd) := tiltedMarkedFieldLaw_probability _ _ _ 0
  obtain ⟨ε, hε_eq⟩ : ∃ ε : ℝ, ε = δ₀ / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hε_eq]; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / (2 * sharedShiftCriticalTilt d) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hε (mul_pos two_pos hρ)
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = sharedShiftCriticalTilt d + 2 * ε := ⟨_, rfl⟩
  have hqM : exponentialIntensity (sharedShiftCriticalDaryLaw d hd) q ≤ M :=
    hM q ⟨by rw [hq_eq]; linarith, by rw [hq_eq, hε_eq]; linarith⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = (1 + d + 4 * d ^ 2 : ℝ) ^ δ *
      (1 + (1 - sharedShiftCriticalTilt d) / ε) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    exact mul_nonneg (by positivity) (by have := div_nonneg ha.le hε.le; linarith)
  refine ⟨δ, ENNReal.ofReal ((d : ℝ) * K₁) * (1 + M), hδpos,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.coe_lt_top⟩), ?_⟩
  intro y hy
  have hg : Measurable (fun p => siblingWeight d p ^ δ) := (measurable_siblingWeight d).pow_const δ
  have hdens : Measurable (fun z : ℝ => ENNReal.ofReal
      (if 0 ≤ y + z then 1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0)) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ (by fun_prop) measurable_const)
    exact measurableSet_le measurable_const (measurable_const.add measurable_id)
  have hF : Measurable (fun q : ℝ × (Reproduction × ℕ) => ENNReal.ofReal
      (if 0 ≤ y + q.1 then 1 + (1 - sharedShiftCriticalTilt d) * (y + q.1) else 0) *
        siblingWeight d q.2 ^ δ) :=
    (hdens.comp measurable_fst).mul (hg.comp measurable_snd)
  have hκm : Measurable (fun z => (sibKernel d hd z).map (fun p => (z, p))) :=
    measurable_map_section (sibKernel d hd) (T := fun q => q) measurable_id'
  have hjoint : (tiltedLaw0 d hd).map (fun m =>
      (criticalRootMarkedDisplacement m, criticalRootLitterMark m)) =
      (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)).bind
        (fun z => (sibKernel d hd z).map (fun p => (z, p))) :=
    selectedIncrementSiblingKernel_jointLaw _ _ _
  have hdisp : Measurable criticalRootMarkedDisplacement :=
    LhutTransform.measurable_markedPosition 0 1
  have hcount : ∀ᵐ r ∂sharedShiftCriticalDaryLaw d hd, r.1 = d := by
    have hs : MeasurableSet {k : ℕ | k = d} := measurableSet_singleton _
    rw [← ae_map_iff measurable_fst.aemeasurable hs, (criticalDaryLaw_isCriticalLaw d hd).count,
      ae_dirac_iff hs]
  have hint : (∫⁻ r, ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (q * r.2 i))
      ∂sharedShiftCriticalDaryLaw d hd) =
      exponentialIntensity (sharedShiftCriticalDaryLaw d hd) q := by
    rw [exponentialIntensity, lintegral_intensity _ (by fun_prop)]
  have hrow_r (r : Reproduction) (hr : r.1 = d) :
      ∑' j : ℕ, rootWeight d j r * boundFn d δ (restrictActive r, j) ≤
        ENNReal.ofReal (d * K₁) * (1 + ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (q * r.2 i))) := by
    calc
      _ ≤ ∑' j : ℕ, (if j ∈ Finset.Icc 1 d then
            ENNReal.ofReal (K₁ * Real.exp (q * cap r)) else 0) := by
        refine ENNReal.tsum_le_tsum fun j => (root_term_le d hd hε hδ hr j).trans_eq ?_
        rw [hK₁, hq_eq]
      _ = ∑ j ∈ Finset.Icc 1 d, ENNReal.ofReal (K₁ * Real.exp (q * cap r)) := by
        rw [tsum_eq_sum (s := Finset.Icc 1 d) (fun j hj => ite_eq_right hj)]
        exact Finset.sum_congr rfl fun j hj => ite_eq_left hj
      _ = ENNReal.ofReal (d * K₁) * ENNReal.ofReal (Real.exp (q * cap r)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hK₁0)]
        congr 1
        ring
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sum_of_nonneg
          (fun _ _ => (Real.exp_pos _).le), ← ENNReal.ofReal_add zero_le_one
          (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (exp_cap_le r)
  have hR : ∫⁻ r, ∑' j : ℕ, rootWeight d j r * boundFn d δ (restrictActive r, j)
      ∂sharedShiftCriticalDaryLaw d hd ≤ ENNReal.ofReal (d * K₁) * (1 + M) := by
    calc
      _ ≤ ∫⁻ r, ENNReal.ofReal (d * K₁) *
            (1 + ∑ i : Fin r.1, ENNReal.ofReal (Real.exp (q * r.2 i)))
            ∂sharedShiftCriticalDaryLaw d hd := by
        apply lintegral_mono_ae
        filter_upwards [hcount] with r hr
        exact hrow_r r hr
      _ = ENNReal.ofReal (d * K₁) *
            (1 + exponentialIntensity (sharedShiftCriticalDaryLaw d hd) q) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const,
          lintegral_const, measure_univ, mul_one, hint]
      _ ≤ _ := mul_le_mul_right (add_le_add_right hqM 1) _
  calc
    _ = ∫⁻ z, ∫⁻ p, ENNReal.ofReal
          (if 0 ≤ y + z then 1 + (1 - sharedShiftCriticalTilt d) * (y + z) else 0) *
          siblingWeight d p ^ δ ∂sibKernel d hd z
          ∂tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d) :=
      lintegral_congr fun z => (lintegral_const_mul _ hg).symm
    _ = ∫⁻ q, ENNReal.ofReal
          (if 0 ≤ y + q.1 then 1 + (1 - sharedShiftCriticalTilt d) * (y + q.1) else 0) *
          siblingWeight d q.2 ^ δ
          ∂(tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)).bind
            (fun z => (sibKernel d hd z).map (fun p => (z, p))) := by
      rw [Measure.lintegral_bind hκm.aemeasurable hF.aemeasurable]
      refine lintegral_congr fun z => ?_
      rw [lintegral_map hF measurable_prodMk_left]
    _ = ∫⁻ m, ENNReal.ofReal (if 0 ≤ y + criticalRootMarkedDisplacement m then
            1 + (1 - sharedShiftCriticalTilt d) * (y + criticalRootMarkedDisplacement m) else 0) *
          siblingWeight d (criticalRootLitterMark m) ^ δ ∂tiltedLaw0 d hd := by
      rw [← hjoint, lintegral_map hF (hdisp.prodMk measurable_rootLitterMark)]
    _ ≤ ∫⁻ m, ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * y) *
          boundFn d δ (criticalRootLitterMark m) ∂tiltedLaw0 d hd := by
      apply lintegral_mono_ae
      filter_upwards [ae_tiltedMarkedRay (sharedShiftCriticalDaryLaw d hd)
        (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq 0]
        with m hm
      have hv : Present (tree m.1) [m.2 0] := hm 1
      rw [present_cons, degree_tree] at hv
      obtain ⟨hv1, hv2, -⟩ := hv
      have hlt : m.2 0 - 1 < (m.1 []).1 := by omega
      have hd' : criticalRootMarkedDisplacement m = (m.1 []).2 (m.2 0 - 1) := by
        change position 0 m.1 [m.2 0] = _
        rw [position_cons, position_nil, zero_add]
      have hb : boundFn d δ (criticalRootLitterMark m) =
          ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * max 0 ((m.1 []).2 (m.2 0 - 1))) *
            siblingWeight d (criticalRootLitterMark m) ^ δ := by
        simp only [boundFn, criticalRootLitterMark, restrictActive_displacement, hlt,
          ite_true]
      rw [hb, hd', ← mul_assoc]
      exact mul_le_mul_left (weight_shift_le d hd hy _) _
    _ = ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * y) *
          ∫⁻ m, boundFn d δ (criticalRootLitterMark m) ∂tiltedLaw0 d hd :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (1 + (1 - sharedShiftCriticalTilt d) * y) *
          (ENNReal.ofReal (d * K₁) * (1 + M)) := by
      rw [lintegral_tiltedLaw0_mark d hd (measurable_boundFn d δ)]
      exact mul_le_mul_right hR _
    _ = _ := by
      rw [ite_eq_left hy]
      ring

/-! ## Conditioning the next litter on the marked history -/

private abbrev History (k : ℕ) := (Fin k → ℝ) × (Fin k → Reproduction × ℕ)

private def truncate {k : ℕ} (v : History (k + 1)) : History k :=
  (fun i => v.1 i.castSucc, fun i => v.2 i.castSucc)

private theorem measurable_truncate (k : ℕ) : Measurable (truncate (k := k)) :=
  (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd)

/-- The product sibling-mark mass of the section of a history event. -/
private def sliceMass (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (A : Set (History k)) (D : Fin k → ℝ) :
    ℝ≥0∞ :=
  Measure.infinitePi (fun i : Fin k => sibKernel d hd (D i)) (Prod.mk D ⁻¹' A)

private theorem measurable_sliceMass (d : ℕ) (hd : 2 ≤ d) {k : ℕ} {A : Set (History k)}
    (hA : MeasurableSet A) : Measurable (sliceMass d hd A) := by
  have : IsMarkovKernel (sibKernel d hd) := selectedIncrementSiblingKernel_isMarkov _ _ _
  let π : (Fin k → ℝ) → Measure (Fin k → Reproduction × ℕ) :=
    fun D => Measure.infinitePi fun i => sibKernel d hd (D i)
  have hπ : Measurable π := measurable_infinitePi_param _ fun i =>
    (sibKernel d hd).measurable.comp (measurable_pi_apply i)
  let πK : Kernel (Fin k → ℝ) (Fin k → Reproduction × ℕ) := ⟨π, hπ⟩
  have : IsMarkovKernel πK := ⟨fun D => by
    change IsProbabilityMeasure (Measure.infinitePi fun i => sibKernel d hd (D i))
    infer_instance⟩
  exact Kernel.measurable_kernel_prodMk_left (κ := πK) hA

/-- The product of sibling-kernel laws along a finite increment vector. -/
private abbrev sibProd (d : ℕ) (hd : 2 ≤ d) {n : ℕ} (D : Fin n → ℝ) :
    Measure (Fin n → Reproduction × ℕ) :=
  Measure.infinitePi fun i => sibKernel d hd (D i)

/-- Given the increments, the next litter is independent of the earlier litters. -/
private theorem setLIntegral_history (d : ℕ) (hd : 2 ≤ d) {x : ℝ} (hx : 0 ≤ x) (k : ℕ)
    {A : Set (History k)} (hA : MeasurableSet A) {g : Reproduction × ℕ → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
        g (restrictActive (m.1 (criticalSpineAddress m.2 k)), m.2 k) ∂posLaw d hd x =
      ∫⁻ m, (∫⁻ p, g p ∂sibKernel d hd (criticalMarkedIncrements x m k)) *
        sliceMass d hd A (fun i : Fin k => criticalMarkedIncrements x m i) ∂posLaw d hd x := by
  have : IsMarkovKernel (sibKernel d hd) := selectedIncrementSiblingKernel_isMarkov _ _ _
  let B : Set (History (k + 1)) := truncate ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (measurable_truncate k)
  let G0 : History (k + 1) → ℝ≥0∞ := fun v => g (v.2 (Fin.last k))
  have hG0 : Measurable G0 := hg.comp ((measurable_pi_apply _).comp measurable_snd)
  have hΦ := measurable_history x (k + 1)
  have hincr : Measurable (fun m : CriticalMarkedField => fun i : Fin (k + 1) =>
      criticalMarkedIncrements x m i) := Measurable.of_eval fun i =>
    (measurable_pi_apply (i : ℕ)).comp (LhutTransform.measurable_markedIncrements x)
  have hπ : Measurable (fun D : Fin (k + 1) → ℝ => sibProd d hd D) :=
    measurable_infinitePi_param _ fun i =>
      (sibKernel d hd).measurable.comp (measurable_pi_apply i)
  let πK : Kernel (Fin (k + 1) → ℝ) (Fin (k + 1) → Reproduction × ℕ) := ⟨_, hπ⟩
  have : IsMarkovKernel πK := ⟨fun D => by
    change IsProbabilityMeasure (Measure.infinitePi fun i => sibKernel d hd (D i))
    infer_instance⟩
  have hη : Measurable (fun D : Fin (k + 1) → ℝ => (sibProd d hd D).map (fun a => (D, a))) :=
    measurable_map_section πK (T := fun q => q) measurable_id'
  have hjoint : (posLaw d hd x).map (criticalMarkedHistory x (k + 1)) =
      ((posLaw d hd x).map (fun m : CriticalMarkedField => fun i : Fin (k + 1) =>
        criticalMarkedIncrements x m i)).bind
        (fun D => (sibProd d hd D).map (fun a => (D, a))) :=
    positiveMarkedFieldLaw_prefix_jointLaw _ _ _ _ _ hx (k + 1)
  have hinner (D : Fin (k + 1) → ℝ) :
      ∫⁻ v, B.indicator G0 v ∂(sibProd d hd D).map (fun a => (D, a)) =
        (∫⁻ p, g p ∂sibKernel d hd (D (Fin.last k))) *
          sliceMass d hd A (fun i : Fin k => D i.castSucc) := by
    rw [lintegral_map (hG0.indicator hB) measurable_prodMk_left]
    have hpt (a : Fin (k + 1) → Reproduction × ℕ) : B.indicator G0 (D, a) =
        (Prod.mk (fun i : Fin k => D i.castSucc) ⁻¹' A).indicator 1
          (fun i : Fin k => a i.castSucc) * g (a (Fin.last k)) := by
      by_cases ha : (D, a) ∈ B
      · have ha' : (fun i : Fin k => a i.castSucc) ∈
            Prod.mk (fun i : Fin k => D i.castSucc) ⁻¹' A := ha
        rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha', Pi.one_apply, one_mul]
      · have ha' : (fun i : Fin k => a i.castSucc) ∉
            Prod.mk (fun i : Fin k => D i.castSucc) ⁻¹' A := ha
        rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha', zero_mul]
    simp_rw [hpt]
    rw [lintegral_infinitePi_snoc (sibKernel d hd) D
      (measurable_one.indicator (measurable_prodMk_left hA)) hg,
      lintegral_indicator_one (measurable_prodMk_left hA), mul_comm]
    rfl
  have hFm : Measurable (fun D : Fin (k + 1) → ℝ =>
      (∫⁻ p, g p ∂sibKernel d hd (D (Fin.last k))) *
        sliceMass d hd A (fun i : Fin k => D i.castSucc)) :=
    ((hg.lintegral_kernel (κ := sibKernel d hd)).comp (measurable_pi_apply _)).mul
      ((measurable_sliceMass d hd hA).comp
        (Measurable.of_eval fun i => measurable_pi_apply _))
  calc
    _ = ∫⁻ v in B, G0 v ∂(posLaw d hd x).map (criticalMarkedHistory x (k + 1)) := by
      rw [setLIntegral_map hB hG0 hΦ]
      rfl
    _ = ∫⁻ v, B.indicator G0 v
          ∂((posLaw d hd x).map (fun m : CriticalMarkedField => fun i : Fin (k + 1) =>
            criticalMarkedIncrements x m i)).bind
            (fun D => (sibProd d hd D).map (fun a => (D, a))) := by
      rw [lintegral_indicator hB, hjoint]
    _ = ∫⁻ D, ∫⁻ v, B.indicator G0 v ∂(sibProd d hd D).map (fun a => (D, a))
          ∂(posLaw d hd x).map (fun m : CriticalMarkedField => fun i : Fin (k + 1) =>
            criticalMarkedIncrements x m i) :=
      Measure.lintegral_bind hη.aemeasurable (hG0.indicator hB).aemeasurable
    _ = ∫⁻ D, (∫⁻ p, g p ∂sibKernel d hd (D (Fin.last k))) *
          sliceMass d hd A (fun i : Fin k => D i.castSucc)
          ∂(posLaw d hd x).map (fun m : CriticalMarkedField => fun i : Fin (k + 1) =>
            criticalMarkedIncrements x m i) :=
      lintegral_congr fun D => hinner D
    _ = _ := by
      rw [lintegral_map hFm hincr]
      rfl

/-- The common conditional sibling moment for the critical `d`-ary positive law. -/
private theorem conditional_moment (d : ℕ) (hd : 2 ≤ d) :
    ∃ δ : ℝ, ∃ C : ℝ≥0∞, 0 < δ ∧ C < ∞ ∧
      ∀ {x : ℝ}, 0 ≤ x → ∀ k : ℕ,
        ∀ A : Set ((Fin k → ℝ) × (Fin k → Reproduction × ℕ)), MeasurableSet A →
          (∫⁻ m in criticalMarkedHistory x k ⁻¹' A,
            siblingWeight d (m.1 (criticalSpineAddress m.2 k), m.2 k) ^ δ ∂posLaw d hd x) ≤
            C * posLaw d hd x (criticalMarkedHistory x k ⁻¹' A) := by
  obtain ⟨δ, C, hδ, hC, hrow⟩ := row_bound d hd
  refine ⟨δ, C, hδ, hC, fun {x} hx k A hA => ?_⟩
  have : IsMarkovKernel (sibKernel d hd) := selectedIncrementSiblingKernel_isMarkov _ _ _
  have : IsProbabilityMeasure
      (tiltedStepLaw (sharedShiftCriticalDaryLaw d hd) (sharedShiftCriticalTilt d)) :=
    criticalDaryStepLaw_probability d hd
  have hg : Measurable (fun p => siblingWeight d p ^ δ) :=
    (measurable_siblingWeight d).pow_const δ
  have hG : Measurable (fun z => ∫⁻ p, siblingWeight d p ^ δ ∂sibKernel d hd z) :=
    hg.lintegral_kernel
  have hfun : (fun m : CriticalMarkedField =>
      siblingWeight d (m.1 (criticalSpineAddress m.2 k), m.2 k) ^ δ) =
      fun m => (fun p => siblingWeight d p ^ δ)
        (restrictActive (m.1 (criticalSpineAddress m.2 k)), m.2 k) := by
    funext m
    simp only [siblingWeight_restrict]
  have h1 := setLIntegral_history d hd hx k hA (g := fun _ => (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul, lintegral_const, measure_univ, Measure.restrict_apply_univ] at h1
  rw [hfun, setLIntegral_history d hd hx k hA hg, h1]
  have hhk := criticalDary_laplaceLaw_killedHarmonic d hd
  have hT := positiveMarkedFieldLaw_walkTransform (sharedShiftCriticalDaryLaw d hd)
    (sharedShiftCriticalTilt d) (criticalDaryLaw_isCriticalLaw d hd).intensity_eq
    (fun y => if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) hhk hx
  have hh0 : ∀ y : ℝ, 0 ≤ (fun y : ℝ =>
      if 0 ≤ y then 1 + (1 - sharedShiftCriticalTilt d) * y else 0) y := fun y => by
    simp only
    split_ifs with hy
    · nlinarith [tilt_lt_half d hd]
    · exact le_rfl
  have hstep := positive_step_le hT (hhk.2.2.1 x hx) hh0 hhk.1 hhk.2.1 hG
    (fun y hy => hrow y hy) k (measurable_sliceMass d hd hA)
  have hinc := LhutTransform.measurable_markedIncrements x
  have e1 : ∫⁻ m, (∫⁻ p, siblingWeight d p ^ δ ∂sibKernel d hd (criticalMarkedIncrements x m k)) *
      sliceMass d hd A (fun i : Fin k => criticalMarkedIncrements x m i) ∂posLaw d hd x =
      ∫⁻ ξ, (∫⁻ p, siblingWeight d p ^ δ ∂sibKernel d hd (ξ k)) *
        sliceMass d hd A (RealWalk.prefixVec k ξ)
        ∂(posLaw d hd x).map (criticalMarkedIncrements x) :=
    (lintegral_map ((hG.comp (measurable_pi_apply k)).mul
      ((measurable_sliceMass d hd hA).comp (RealWalk.measurable_prefixVec k))) hinc).symm
  have e0 : ∫⁻ m, sliceMass d hd A (fun i : Fin k => criticalMarkedIncrements x m i)
      ∂posLaw d hd x =
      ∫⁻ ξ, sliceMass d hd A (RealWalk.prefixVec k ξ)
        ∂(posLaw d hd x).map (criticalMarkedIncrements x) :=
    (lintegral_map ((measurable_sliceMass d hd hA).comp (RealWalk.measurable_prefixVec k))
      hinc).symm
  rw [e1, e0]
  exact hstep

end BGW.BranchingRandomWalk.CriticalDaryReverseExitLhutSibling
