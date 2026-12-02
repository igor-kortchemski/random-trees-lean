/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.Scaling
public import BGW.Skorokhod.Prefix
import BGW.Skorokhod.Postcomp

/-!
# Clock transfer for the attached-size process

Convergence in probability of the slope and scaling factor allows the random linear clock
to be applied on a proper restriction of the path.
-/

@[expose] public section

namespace BGW.LocallyFinite.NongenericAttachedForest

open Filter MeasureTheory Set
open scoped Topology
open BGW.Skorokhod

noncomputable section

private lemma measurable_timeSpaceScale {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) :
    Measurable (timeSpaceScale (E := ℝ) a hT) := by
  have heval (t : Icc (0 : ℝ) a) :
      Measurable (fun p : D T ℝ × ℝ × Ioi (0 : ℝ) => timeSpaceScale a hT p t) := by
    let c : D T ℝ × ℝ × Ioi (0 : ℝ) → Icc (0 : ℝ) T := fun p =>
      ⟨min (p.2.2 * t) T, le_min (mul_nonneg p.2.2.2.le t.2.1) hT, min_le_right _ _⟩
    have hc : Measurable c := by
      apply Measurable.subtype_mk
      exact ((measurable_subtype_coe.comp measurable_snd.snd).mul_const _).min
        measurable_const
    exact measurable_snd.fst.mul (measurable_eval₂.comp (measurable_fst.prodMk hc))
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (timeSpaceScale (E := ℝ) a hT)
    (inferInstance : MeasurableSpace (D a ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := univ)
    dense_univ ha (mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
  intro t _
  exact (heval t).comap_le

private lemma timeSpaceScale_one_eq {a T : ℝ} (hT : 0 ≤ T) (haT : a ≤ T) (g : D T ℝ) :
    timeSpaceScale a hT (g, 1, ⟨1, one_pos⟩) = restrict haT g := by
  apply BGW.Skorokhod.ext
  intro t
  change 1 * g _ = g _
  rw [one_mul]
  apply congrArg g
  exact Subtype.ext (by simp only [one_mul, min_eq_left (t.2.2.trans haT)])

/-- Slutsky and the J1 continuity theorem for linear time scaling give convergence of the
scaled prefixes when the limiting path is almost surely continuous at the cut time. -/
lemma tendsto_map_randomClock {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → ProbabilityMeasure (Ω n)) {a T : ℝ} (ha : 0 < a) (haT : a < T)
    {X : (n : ℕ) → Ω n → D T ℝ} {Z : (n : ℕ) → Ω n → ℝ × Ioi (0 : ℝ)}
    (hX : ∀ n, Measurable (X n)) (hZ : ∀ n, Measurable (Z n))
    {Q : ProbabilityMeasure (D T ℝ)}
    (hQ : Tendsto (fun n => (P n).map (X n)) atTop (𝓝 Q))
    (hcont : ∀ᵐ f : D T ℝ ∂(Q : Measure (D T ℝ)), ContinuousAt f ⟨a, ha.le, haT.le⟩)
    (herr : ∀ ε > 0, Tendsto (fun n =>
      (P n : Measure (Ω n)).real {ω | ε < dist (Z n ω) (1, ⟨1, one_pos⟩)}) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).map (fun ω =>
      timeSpaceScale a (ha.le.trans haT.le) (X n ω, Z n ω))) atTop
      (𝓝 (Q.map (restrict haT.le))) := by
  let T₀ : D T ℝ × ℝ × Ioi (0 : ℝ) → D a ℝ := timeSpaceScale a (ha.le.trans haT.le)
  let F : D T ℝ → D T ℝ × ℝ × Ioi (0 : ℝ) := fun f => (f, 1, ⟨1, one_pos⟩)
  have hF : Measurable F := measurable_id.prodMk measurable_const
  have hT₀ : Measurable T₀ := measurable_timeSpaceScale (ha.le.trans haT.le) ha.le
  have hlim := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error P hX hZ hQ herr
  have hAE : ∀ᵐ q ∂(Q.map F : Measure (D T ℝ × ℝ × Ioi (0 : ℝ))),
      ContinuousAt T₀ q := by
    apply (ae_map_iff hF.aemeasurable (measurableSet_of_continuousAt T₀)).mpr
    filter_upwards [hcont] with f hf
    exact continuousAt_timeSpaceScale ha haT hf
  have hmap := BGW.Probability.tendsto_map_of_ae_continuousAt hlim
    (fun _ => hT₀.aemeasurable) hAE
  have hleft (n : ℕ) :
      ((P n).map (fun ω => (X n ω, Z n ω))).map T₀ =
        (P n).map (T₀ ∘ fun ω => (X n ω, Z n ω)) :=
    Subtype.ext (Measure.map_map hT₀ ((hX n).prodMk (hZ n)))
  have hright : (Q.map F).map T₀ = Q.map (restrict haT.le) := by
    apply Subtype.ext
    change ((Q : Measure (D T ℝ)).map F).map T₀ = _
    rw [Measure.map_map hT₀ hF]
    congr 1
    exact funext fun f => timeSpaceScale_one_eq (ha.le.trans haT.le) haT.le f
  change Tendsto (fun i => ((P i).map (fun ω => (X i ω, Z i ω))).map T₀) atTop
    (𝓝 ((Q.map F).map T₀)) at hmap
  simpa only [hleft, hright, Function.comp_def] using hmap

end

end BGW.LocallyFinite.NongenericAttachedForest
