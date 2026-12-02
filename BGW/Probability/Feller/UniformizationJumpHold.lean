/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.JumpHold
public import BGW.Probability.Feller.Uniformization

import all BGW.Probability.Feller.UniformizationJumpHoldAuxJoint

/-!
# Uniformization of a normalized minimal jump-and-hold path

A real destination-rate kernel determines a normalized cemetery jump chain. If its total rate is
uniformly bounded, padding destination jumps with self-loops gives the embedded chain of a
constant-rate Poisson-clocked chain. The main statement identifies the resulting real-path laws.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.Feller

open BGW.Skorokhod

private theorem measurable_smul_measure_jumpHold {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {w : α → ℝ≥0∞} {μ : α → Measure β}
    (hw : Measurable w) (hμ : Measurable μ) : Measurable (fun x => w x • μ x) := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [Measure.smul_apply, smul_eq_mul]
  exact hw.mul ((Measure.measurable_coe hs).comp hμ)

/-- The total destination rate at a real state, extended by zero at the cemetery. -/
noncomputable def jumpHoldRate (J : Kernel ℝ ℝ) (z : WithTop ℝ) : ℝ≥0∞ :=
  z.recTopCoe 0 fun y => J y Set.univ

/--
The normalized cemetery jump chain. A zero-rate real row and the cemetery row are Dirac. A real
row of infinite mass is the zero measure because `⊤⁻¹ = 0`. The kernel is Markov precisely when
all real total rates are finite; see `isMarkovKernel_normalizedJumpHoldKernel`.
-/
noncomputable def normalizedJumpHoldKernel (J : Kernel ℝ ℝ) :
    Kernel (WithTop ℝ) (WithTop ℝ) where
  toFun z := z.recTopCoe (Measure.dirac ⊤) fun y =>
    if J y Set.univ = 0 then Measure.dirac (y : WithTop ℝ)
    else (J y Set.univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))
  measurable' := by
    have hq : Measurable (fun y : ℝ => J y Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable J)
    have hmap : Measurable (fun y : ℝ =>
        (J y).map (fun r : ℝ => (r : WithTop ℝ))) := by
      have heq : (fun y : ℝ => (J y).map (fun r : ℝ => (r : WithTop ℝ))) =
          J.map (fun r : ℝ => (r : WithTop ℝ)) := by
        funext y
        exact (Kernel.map_apply J WithTop.measurable_coe y).symm
      rw [heq]
      exact Kernel.measurable _
    have hreal : Measurable (fun y : ℝ =>
        if J y Set.univ = 0 then Measure.dirac (y : WithTop ℝ)
        else (J y Set.univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))) := by
      apply Measurable.ite (hq (measurableSet_singleton 0))
      · exact Measure.measurable_dirac.comp WithTop.measurable_coe
      · exact measurable_smul_measure_jumpHold hq.inv hmap
    have heq : (fun z : WithTop ℝ => z.recTopCoe (Measure.dirac ⊤) fun y =>
        if J y Set.univ = 0 then Measure.dirac (y : WithTop ℝ)
        else (J y Set.univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))) =
        ({⊤} : Set (WithTop ℝ)).piecewise (fun _ => Measure.dirac ⊤) (fun z =>
          if J (z.untopD 0) Set.univ = 0 then
            Measure.dirac ((z.untopD 0 : ℝ) : WithTop ℝ)
          else (J (z.untopD 0) Set.univ)⁻¹ •
            (J (z.untopD 0)).map (fun r : ℝ => (r : WithTop ℝ))) := by
      funext z
      induction z using WithTop.recTopCoe with
      | top => simp
      | coe y => rfl
    rw [heq]
    exact measurable_const.piecewise (measurableSet_singleton ⊤)
      (hreal.comp (WithTop.measurable_untopD 0))

/-- Finite real destination rates make the normalized cemetery jump chain Markov. -/
theorem isMarkovKernel_normalizedJumpHoldKernel (J : Kernel ℝ ℝ)
    (hfin : ∀ y, J y Set.univ ≠ ⊤) :
    IsMarkovKernel (normalizedJumpHoldKernel J) := by
  constructor
  intro z
  constructor
  induction z using WithTop.recTopCoe with
  | top => simp [normalizedJumpHoldKernel]
  | coe y =>
      change (if J y Set.univ = 0 then Measure.dirac (y : WithTop ℝ)
        else (J y Set.univ)⁻¹ • (J y).map (fun r : ℝ => (r : WithTop ℝ))) Set.univ = 1
      by_cases hy : J y Set.univ = 0
      · simp [hy]
      · rw [ite_eq_right hy, Measure.smul_apply,
          Measure.map_apply WithTop.measurable_coe MeasurableSet.univ]
        simp only [Set.preimage_univ, smul_eq_mul]
        exact ENNReal.inv_mul_cancel hy (hfin y)

/--
For finite positive `C` and destination rates at most `C`, padding by self-loops gives a Markov
kernel. For `0 < C < ⊤`, `q(y) = ⊤` gives infinite row mass. A zero-rate row is
Dirac. Outside that domain, `C = ⊤` gives Dirac rows, `C = 0 < q(y)` gives infinite row mass, and
`C = q(y) = 0` gives a Dirac row. Finite `q(y) > C > 0` clips the padding coefficient to zero and
leaves mass greater than one.
-/
noncomputable def jumpHoldPaddedKernel (J : Kernel ℝ ℝ) (C : ℝ≥0∞) : Kernel ℝ ℝ where
  toFun y := (1 - C⁻¹ * J y Set.univ) • Measure.dirac y + C⁻¹ • J y
  measurable' := by
    have hq : Measurable (fun y : ℝ => J y Set.univ) :=
      (Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable J)
    have hself : Measurable (fun y : ℝ => 1 - C⁻¹ * J y Set.univ) :=
      measurable_const.sub (measurable_const.mul hq)
    exact (measurable_smul_measure_jumpHold hself Measure.measurable_dirac).add
      (measurable_smul_measure_jumpHold measurable_const (Kernel.measurable J))

/-- A bounded destination-rate kernel has Markov padded rows. -/
theorem isMarkovKernel_jumpHoldPaddedKernel (J : Kernel ℝ ℝ) {C : ℝ≥0∞}
    (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤) (hq : ∀ y, J y Set.univ ≤ C) :
    IsMarkovKernel (jumpHoldPaddedKernel J C) := by
  constructor
  intro y
  constructor
  change ((1 - C⁻¹ * J y Set.univ) • Measure.dirac y + C⁻¹ • J y) Set.univ = 1
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hle : C⁻¹ * J y Set.univ ≤ 1 := by
    calc
      C⁻¹ * J y Set.univ ≤ C⁻¹ * C := by gcongr; exact hq y
      _ = 1 := ENNReal.inv_mul_cancel hC₀ hCtop
  exact tsub_add_cancel_of_le hle

private theorem map_comp_eq_uniformizedPathLaw_of_retained
    {S : Type*} [MeasurableSpace S] (μ : Measure S)
    (J : Kernel ℝ ℝ) {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ y, J y Set.univ ≤ C)
    (hκ : IsMarkovKernel (normalizedJumpHoldKernel J)) (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → JumpHold.AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (G : JumpHold.AbsorbedPath (T : ℝ) → D (T : ℝ) ℝ) (hG : Measurable G)
    (hGeval : ∀ᵐ p ∂JumpHold.pathLaw (normalizedJumpHoldKernel J) hκ x F,
      ∀ t, G p t = (p.1 t).recTopCoe 0 id)
    (U : S → (ℕ → ℝ) × (ℕ → ℝ)) (hU : Measurable U)
    (R : S → (ℕ → WithTop ℝ) × (ℕ → ℝ)) (hR : Measurable R)
    (humap : μ.map U = @uniformizedSourceLaw (jumpHoldPaddedKernel J C)
      (isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq) x)
    (hmap : μ.map R = JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x)
    (hraw : ∀ᵐ w ∂μ, ∀ t : Set.Icc (0 : ℝ) (T : ℝ), (F (R w)).1 t =
      (uniformizedRawValue (U w).1 (U w).2 C.toNNReal t.1 : WithTop ℝ)) :
    letI := isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq
    (JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x).map (G ∘ F) =
      uniformizedPathLaw (jumpHoldPaddedKernel J C) C.toNNReal T x := by
  let _ := isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq
  have huniform : MeasurePreserving U μ
      (uniformizedSourceLaw (jumpHoldPaddedKernel J C) x) := ⟨hU, humap⟩
  have hpath : MeasurePreserving (F ∘ R) μ
      (JumpHold.pathLaw (normalizedJumpHoldKernel J) hκ x F) := by
    refine ⟨hF.comp hR, ?_⟩
    rw [← Measure.map_map hF hR, hmap]
    rfl
  have hretained : ∀ᵐ w ∂μ, ∀ t : Set.Icc (0 : ℝ) (T : ℝ),
      G (F (R w)) t = uniformizedRawValue (U w).1 (U w).2 C.toNNReal t.1 := by
    filter_upwards [hpath.quasiMeasurePreserving.ae hGeval, hraw] with w hGw hw
    intro t
    change (G ((F ∘ R) w)) t = _
    rw [hGw t]
    exact congrArg (JumpHold.extend id) (hw t)
  have hpoint : ∀ᵐ w ∂μ,
      (G ∘ F) (R w) = uniformizedPath T (U w).1 (U w).2 C.toNNReal := by
    filter_upwards [hretained, huniform.quasiMeasurePreserving.ae
      (ae_uniformizedPath_eval (jumpHoldPaddedKernel J C) C.toNNReal T x)] with w hw hu
    ext t
    exact (hw t).trans (hu t).symm
  rw [← hmap, Measure.map_map (hG.comp hF) hR]
  calc
    _ = μ.map (fun w => uniformizedPath T (U w).1 (U w).2 C.toNNReal) :=
      Measure.map_congr hpoint
    _ = (μ.map U).map (fun u => uniformizedPath T u.1 u.2 C.toNNReal) :=
      (Measure.map_map (measurable_uniformizedPath T C.toNNReal) hU).symm
    _ = uniformizedPathLaw (jumpHoldPaddedKernel J C) C.toNNReal T x := by
      rw [humap]
      rfl

/--
The real-path law of normalized minimal jump-and-hold is its padded uniformization. The canonical
`hκ` follows from `isMarkovKernel_normalizedJumpHoldKernel`. `_hG` is a domain-fixing hypothesis:
it makes the totalized `Measure.map` a genuine pushforward.
-/
theorem normalizedJumpHold_realPathLaw_eq_uniformizedPathLaw
    (J : Kernel ℝ ℝ) {C : ℝ≥0∞} (hC₀ : C ≠ 0) (hCtop : C ≠ ⊤)
    (hq : ∀ y, J y Set.univ ≤ C)
    (hκ : IsMarkovKernel (normalizedJumpHoldKernel J)) (x : ℝ) (T : ℝ≥0)
    (F : ((ℕ → WithTop ℝ) × (ℕ → ℝ)) → JumpHold.AbsorbedPath (T : ℝ))
    (hF : Measurable F)
    (hFeval : ∀ᵐ w ∂JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x,
      ∀ t, (F w).1 t = JumpHold.minimalPathValue w.1 (jumpHoldRate J) w.2 t.1)
    (G : JumpHold.AbsorbedPath (T : ℝ) → D (T : ℝ) ℝ) (_hG : Measurable G)
    (hGeval : ∀ᵐ p ∂JumpHold.pathLaw (normalizedJumpHoldKernel J) hκ x F,
      ∀ t, G p t = (p.1 t).recTopCoe 0 id) :
    letI := isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq
    (JumpHold.pathLaw (normalizedJumpHoldKernel J) hκ x F).map G =
      uniformizedPathLaw (jumpHoldPaddedKernel J C) C.toNNReal T x := by
  change ((JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x).map F).map G = _
  rw [Measure.map_map _hG hF]
  let _ := UniformizationJumpHoldAux.isMarkovKernel_markedKernel J hC₀ hCtop hq
  let μ := UniformizationJumpHoldAux.markedRetentionLaw J C x
  let U := UniformizationJumpHoldAux.markedSourceProjection ∘
    (Prod.fst : UniformizationJumpHoldAux.RetentionSource → _)
  let R := UniformizationJumpHoldAux.retainedSource (fun y => J y univ) C
  have hR : Measurable R := UniformizationJumpHoldAux.measurable_retainedSource
    ((Measure.measurable_coe MeasurableSet.univ).comp (Kernel.measurable J)) C
  have hU : Measurable U :=
    UniformizationJumpHoldAux.measurable_markedSourceProjection.comp measurable_fst
  have humap : μ.map U = @uniformizedSourceLaw (jumpHoldPaddedKernel J C)
      (isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq) x := by
    let _ := isMarkovKernel_jumpHoldPaddedKernel J hC₀ hCtop hq
    exact UniformizationJumpHoldAux.map_markedRetentionProjection J C _ x (fun y => add_comm _ _)
  have hmap : μ.map R = JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x := by
    let _ := hκ
    let _ : IsProbabilityMeasure μ :=
      UniformizationJumpHoldAux.isProbabilityMeasure_markedRetentionLaw J C x
    apply UniformizationJumpHoldAux.map_eq_sourceLaw_of_unitPairLaw μ
      (normalizedJumpHoldKernel J) hκ x R hR
      (UniformizationJumpHoldAux.ae_retainedSource_initial J C x)
    intro n
    exact UniformizationJumpHoldAux.retained_unitPairLaw J hC₀ hCtop hq x
      (normalizedJumpHoldKernel J) (fun _ => rfl) n
  apply map_comp_eq_uniformizedPathLaw_of_retained μ J hC₀ hCtop hq hκ
    x T F hF G _hG hGeval U hU R hR humap hmap
  have hsource : MeasurePreserving R μ (JumpHold.sourceLaw (normalizedJumpHoldKernel J) hκ x) :=
    ⟨hR, hmap⟩
  filter_upwards [hsource.quasiMeasurePreserving.ae hFeval,
    UniformizationJumpHoldAux.ae_retainedRawValue J (jumpHoldRate J) (fun _ => rfl)
      hC₀ hCtop hq x] with w hf hw
  intro t
  exact (hf t).trans (hw t.1 t.2.1)

end BGW.Probability.Feller
