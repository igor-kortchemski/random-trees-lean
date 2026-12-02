/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.NoncrossingTreeCoding
import BGW.Laminations.UniformlyEmbeddedTreeAuxFinite
import BGW.Laminations.ConditionedDissectionBrownianAux
import all BGW.Laminations.RootModifiedResidualWalkAuxWeak

/-!
# Brownian coding from jointly convergent walks and vanishing relative heights

The walk-height laws are represented almost surely by the basic Skorokhod representation.
Finite row support recovers sample trees for the deterministic coding criterion, and the
compact sets inside each walk-height fibre are controlled by fibrewise maxima and minima of
the test function.
-/

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open BGW BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped Classical ENNReal Topology BGW.Laminations

noncomputable section

namespace BGW.Laminations.RootModifiedResidualWalk

attribute [local instance] noncrossingTreeMeasurableSpace noncrossingTreeDiscreteMeasurableSpace

private theorem measurable_of_eq_zero_off_finite {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] {s : Set S} (hs : s.Finite) (c : S → ℝ)
    (hc : ∀ x ∉ s, c x = 0) : Measurable c := by
  intro t _
  have h1 : MeasurableSet (c ⁻¹' t ∩ s) := (hs.subset inter_subset_right).measurableSet
  by_cases h0 : (0 : ℝ) ∈ t
  · have he : c ⁻¹' t = (c ⁻¹' t ∩ s) ∪ sᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hc x hx, h0]
    rw [he]
    exact h1.union hs.measurableSet.compl
  · have he : c ⁻¹' t = c ⁻¹' t ∩ s := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx]
      · simp [hx, hc x hx, h0]
    rw [he]
    exact h1

private theorem brownian_of_walk_height
    (P : (n : ℕ) → ProbabilityMeasure (NoncrossingTree (n + 1)))
    (B : ℕ → ℝ) (hB : ∀ n, 0 < B (n + 1))
    (hW : Tendsto (fun n => (P n).map (fun θ =>
      stepPath (shape (Nat.succ_pos n) θ).increments (B (n + 1)))) atTop (𝓝 (levyExcLaw 2)))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop,
      (P n : Measure (NoncrossingTree (n + 1))).real
        {θ | ε ≤ ((shape (Nat.succ_pos n) θ).treeHeight : ℝ) / (n + 1 : ℕ)} < δ) :
    Tendsto (fun n => (P n).map noncrossingTreeCompacts) atTop (𝓝 brownianTriangulationLaw) := by
  let W (n : ℕ) (θ : NoncrossingTree (n + 1)) : D 1 ℝ :=
    stepPath (shape (Nat.succ_pos n) θ).increments (B (n + 1))
  let H (n : ℕ) (θ : NoncrossingTree (n + 1)) : ℝ :=
    ((shape (Nat.succ_pos n) θ).treeHeight : ℝ) / (n + 1 : ℕ)
  let F (n : ℕ) (θ : NoncrossingTree (n + 1)) : D 1 ℝ × ℝ := (W n θ, H n θ)
  let V (n : ℕ) (θ : NoncrossingTree (n + 1)) : NonemptyCompacts ClosedDisk :=
    noncrossingTreeCompacts θ
  let Q := (levyExcLaw 2).map (fun Z => (Z, (0 : ℝ)))
  have hQ : Tendsto (fun n => (P n).map (fun θ => (W n θ, (0 : ℝ)))) atTop (𝓝 Q) := by
    have h0 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hW
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ))))
    apply h0.congr'
    filter_upwards with n
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_id.prodMk measurable_const) measurable_from_top]
    rfl
  let C := Σ n : ℕ, NoncrossingTree (n + 1)
  let _ : MeasurableSpace C := ⊤
  let _ : DiscreteMeasurableSpace C := ⟨fun _ => trivial⟩
  let e (n : ℕ) (θ : NoncrossingTree (n + 1)) : C := ⟨n, θ⟩
  let M (n : ℕ) : ProbabilityMeasure C := (P n).map (e n)
  let Wc (c : C) : D 1 ℝ := W c.1 c.2
  let Hc (c : C) : ℝ := H c.1 c.2
  let Fc (c : C) : D 1 ℝ × ℝ := (Wc c, Hc c)
  have hmap (n : ℕ) (G : C → D 1 ℝ × ℝ) :
      (M n).map G = (P n).map (fun θ => G ⟨n, θ⟩) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [M, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_from_top measurable_from_top]
    rfl
  have hQ' : Tendsto (fun n => (M n).map (fun c => (Wc c, (0 : ℝ)))) atTop (𝓝 Q) :=
    hQ.congr fun n => (hmap n _).symm
  have hlimC : Tendsto (fun n => (M n).map Fc) atTop (𝓝 Q) := by
    apply weak_transfer M (fun _ c => (Wc c, (0 : ℝ))) (fun _ => Fc)
      (fun _ => measurable_from_top) (fun _ => measurable_from_top) hQ'
    intro ε δ hε hδ
    filter_upwards [hH ε δ hε hδ] with n hn
    change ((M n : Measure C) {c | ε ≤ dist (Wc c, (0 : ℝ)) (Fc c)}).toReal < δ
    change (((P n).map (e n) : Measure C) _).toReal < δ
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_from_top
      MeasurableSet.of_discrete]
    have he : (e n) ⁻¹' {c | ε ≤ dist (Wc c, (0 : ℝ)) (Fc c)} =
        {θ | ε ≤ ((shape (Nat.succ_pos n) θ).treeHeight : ℝ) / (n + 1 : ℕ)} := by
      ext θ
      simp only [mem_preimage, mem_ofPred_eq, Fc, Prod.dist_eq, dist_self, dist_zero_left,
        max_eq_right (norm_nonneg _), Real.norm_of_nonneg (show 0 ≤ Hc (e n θ) by
          dsimp [Hc, H]; positivity)]
      rfl
    exact he ▸ hn
  have hlim : Tendsto (fun n => (P n).map (F n)) atTop (𝓝 Q) :=
    hlimC.congr fun n => hmap n Fc
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hlim
  have hY₁ : (volume : Measure unitInterval).map (Prod.fst ∘ Y) =
      (levyExcLaw 2 : Measure (D 1 ℝ)) := by
    rw [← Measure.map_map measurable_fst hY, hYlaw]
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    have hF : Measurable (fun Z : D 1 ℝ => (Z, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.map_map measurable_fst hF]
    simp [Function.comp_def]
  have hY₂ : ∀ᵐ ω ∂(volume : Measure unitInterval), (Y ω).2 = (0 : ℝ) := by
    apply (ae_map_iff hY.aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mp
    rw [hYlaw]
    simp only [Q, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id.prodMk measurable_const).aemeasurable
      (measurableSet_eq_fun measurable_snd measurable_const)).mpr (ae_of_all _ fun _ => rfl)
  have hsupp : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ n, X n ω ∈ Set.range (F n) := by
    rw [ae_all_iff]
    intro n
    have hfin : MeasurableSet (Set.range (F n)) := (Set.finite_range (F n)).measurableSet
    apply (ae_map_iff (hX n).aemeasurable hfin).mp
    rw [hXlaw n, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_from_top.aemeasurable hfin).mpr
      (ae_of_all _ fun θ => ⟨θ, rfl⟩)
  obtain ⟨g, hg, hglaw, hgood⟩ := ConditionedDissection.exists_brownian_path_section
  let Z := Prod.fst ∘ Y
  have hZ : Measurable Z := measurable_fst.comp hY
  let Φ : unitInterval → NonemptyCompacts ClosedDisk := continuousCompacts ∘ g ∘ Z
  have hΦ : Measurable Φ := measurable_continuousCompacts.comp (hg.comp hZ)
  have hlimit : (volume : Measure unitInterval).map Φ =
      (brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) := by
    rw [← Measure.map_map measurable_continuousCompacts (hg.comp hZ),
      ← Measure.map_map hg hZ, hY₁, hglaw, brownianTriangulationLaw_eq_map,
      ProbabilityMeasure.toMeasure_map]
  have hpoint : ∀ᵐ ω ∂(volume : Measure unitInterval),
      ∀ θ : (n : ℕ) → NoncrossingTree (n + 1), (∀ n, F n (θ n) = X n ω) →
        Tendsto (fun n => V n (θ n)) atTop (𝓝 (Φ ω)) := by
    rw [← hY₁] at hgood
    filter_upwards [hconv, hY₂, ae_of_ae_map hZ.aemeasurable hgood] with ω hω hω2 he θ hθ
    obtain ⟨hZeq, hreg, hloop, hmin⟩ := he
    have hWalk : Tendsto (fun n => stepPath (shape (Nat.succ_pos n) (θ n)).increments
        (B (n + 1))) atTop (𝓝 (ofContinuous (T := 1) (Real.sqrt 2 • g (Z ω)))) := by
      rw [← hZeq]
      apply (continuous_fst.continuousAt.tendsto.comp hω).congr'
      filter_upwards with n
      change (X n ω).1 = _
      rw [← hθ n]
    have hHeight : Tendsto (fun n => ((shape (Nat.succ_pos n) (θ n)).treeHeight : ℝ) /
        (n + 1 : ℕ)) atTop (𝓝 0) := by
      rw [← hω2]
      apply (continuous_snd.continuousAt.tendsto.comp hω).congr'
      filter_upwards with n
      change (X n ω).2 = _
      rw [← hθ n]
    have h := tendsto_noncrossingTreeCompacts_continuous (Real.sqrt 2 • g (Z ω))
      (fun n => Nat.succ_pos n) θ (fun n => B (n + 1)) hB hHeight hWalk hreg.1 hloop hmin
    rw [continuousCompacts_smul _ (by positivity : 0 < Real.sqrt 2)] at h
    exact h
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint (n : ℕ) : ∫ x, f x ∂((P n).map noncrossingTreeCompacts :
      Measure (NonemptyCompacts ClosedDisk)) =
        ∫ θ, f (V n θ) ∂(P n : Measure (NoncrossingTree (n + 1))) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map measurable_from_top.aemeasurable f.continuous.aestronglyMeasurable
  have hL : ∫ x, f x ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)) =
      ∫ ω, f (Φ ω) ∂(volume : Measure unitInterval) := by
    rw [← hlimit]
    exact integral_map hΦ.aemeasurable f.continuous.aestronglyMeasurable
  simp only [hint, hL]
  -- A fibrewise selection of test values converges by dominated convergence.
  have key : ∀ c : (n : ℕ) → D 1 ℝ × ℝ → ℝ, (∀ n x, |c n x| ≤ ‖f‖) →
      (∀ n x, x ∉ Set.range (F n) → c n x = 0) →
      (∀ n θ, ∃ θ', F n θ' = F n θ ∧ c n (F n θ) = f (V n θ')) →
      Tendsto (fun n => ∫ θ, c n (F n θ) ∂(P n : Measure (NoncrossingTree (n + 1)))) atTop
        (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    intro c hcb hc0 hcsel
    have hcm (n : ℕ) : Measurable (c n) :=
      measurable_of_eq_zero_off_finite (Set.finite_range (F n)) (c n) (hc0 n)
    have heq (n : ℕ) : ∫ θ, c n (F n θ) ∂(P n : Measure (NoncrossingTree (n + 1))) =
        ∫ ω, c n (X n ω) ∂(volume : Measure unitInterval) := by
      have h1 : ∫ x, c n x ∂((P n : Measure (NoncrossingTree (n + 1))).map (F n)) =
          ∫ θ, c n (F n θ) ∂(P n : Measure (NoncrossingTree (n + 1))) :=
        integral_map measurable_from_top.aemeasurable (hcm n).aestronglyMeasurable
      have h2 : ∫ x, c n x ∂(Measure.map (X n) (volume : Measure unitInterval)) =
          ∫ ω, c n (X n ω) ∂(volume : Measure unitInterval) :=
        integral_map (hX n).aemeasurable (hcm n).aestronglyMeasurable
      rw [← h1, ← h2, hXlaw n, ProbabilityMeasure.toMeasure_map]
    simp only [heq]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun n => ((hcm n).comp (hX n)).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hcb n (X n ω)) ?_
    filter_upwards [hsupp, hpoint] with ω hω hωp
    choose θ hθ using hω
    choose θ' hθ' hθc using fun n => hcsel n (θ n)
    have hf := (f.continuous.tendsto _).comp (hωp θ' fun n => (hθ' n).trans (hθ n))
    apply hf.congr'
    filter_upwards with n
    simp only [Function.comp_apply]
    rw [← hθ n, hθc n]
  let fib (n : ℕ) (x : D 1 ℝ × ℝ) : Finset (NoncrossingTree (n + 1)) :=
    Finset.univ.filter fun θ => F n θ = x
  have hfib (n : ℕ) (x : D 1 ℝ × ℝ) (θ : NoncrossingTree (n + 1)) :
      θ ∈ fib n x ↔ F n θ = x := by
    simp [fib]
  have hmemfib (n : ℕ) (θ : NoncrossingTree (n + 1)) : θ ∈ fib n (F n θ) :=
    (hfib n _ θ).mpr rfl
  have hoff (n : ℕ) (x : D 1 ℝ × ℝ) (hx : x ∉ Set.range (F n)) : ¬ (fib n x).Nonempty := by
    rintro ⟨θ, hθ⟩
    exact hx ⟨θ, (hfib n x θ).mp hθ⟩
  have hfb (n : ℕ) (θ : NoncrossingTree (n + 1)) : |f (V n θ)| ≤ ‖f‖ := by
    simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (V n θ)
  let u (n : ℕ) (x : D 1 ℝ × ℝ) : ℝ :=
    if h : (fib n x).Nonempty then (fib n x).sup' h fun θ => f (V n θ) else 0
  let l (n : ℕ) (x : D 1 ℝ × ℝ) : ℝ :=
    if h : (fib n x).Nonempty then (fib n x).inf' h fun θ => f (V n θ) else 0
  have hu : Tendsto (fun n => ∫ θ, u n (F n θ) ∂(P n : Measure (NoncrossingTree (n + 1))))
      atTop (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    refine key u (fun n x => ?_) (fun n x hx => ?_) (fun n θ => ?_)
    · by_cases h : (fib n x).Nonempty
      · obtain ⟨θ, -, heq⟩ := Finset.exists_mem_eq_sup' h fun θ => f (V n θ)
        simp only [u, h, ↓reduceDIte, heq]
        exact hfb n θ
      · simp [u, h]
    · simp [u, hoff n x hx]
    · have hne : (fib n (F n θ)).Nonempty := ⟨θ, hmemfib n θ⟩
      obtain ⟨θ', hθ', heq⟩ := Finset.exists_mem_eq_sup' hne fun θ => f (V n θ)
      exact ⟨θ', (hfib n _ θ').mp hθ', by simp only [u, hne, ↓reduceDIte, heq]⟩
  have hl : Tendsto (fun n => ∫ θ, l n (F n θ) ∂(P n : Measure (NoncrossingTree (n + 1))))
      atTop (𝓝 (∫ ω, f (Φ ω) ∂(volume : Measure unitInterval))) := by
    refine key l (fun n x => ?_) (fun n x hx => ?_) (fun n θ => ?_)
    · by_cases h : (fib n x).Nonempty
      · obtain ⟨θ, -, heq⟩ := Finset.exists_mem_eq_inf' h fun θ => f (V n θ)
        simp only [l, h, ↓reduceDIte, heq]
        exact hfb n θ
      · simp [l, h]
    · simp [l, hoff n x hx]
    · have hne : (fib n (F n θ)).Nonempty := ⟨θ, hmemfib n θ⟩
      obtain ⟨θ', hθ', heq⟩ := Finset.exists_mem_eq_inf' hne fun θ => f (V n θ)
      exact ⟨θ', (hfib n _ θ').mp hθ', by simp only [l, hne, ↓reduceDIte, heq]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · refine integral_mono Integrable.of_finite Integrable.of_finite (fun θ => ?_)
    have hne : (fib n (F n θ)).Nonempty := ⟨θ, hmemfib n θ⟩
    simp only [l, hne, ↓reduceDIte]
    exact Finset.inf'_le (f := fun θ => f (V n θ)) (hmemfib n θ)
  · refine integral_mono Integrable.of_finite Integrable.of_finite (fun θ => ?_)
    have hne : (fib n (F n θ)).Nonempty := ⟨θ, hmemfib n θ⟩
    simp only [u, hne, ↓reduceDIte]
    exact Finset.le_sup' (f := fun θ => f (V n θ)) (hmemfib n θ)

end BGW.Laminations.RootModifiedResidualWalk
