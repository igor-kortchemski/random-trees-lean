/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.SkorokhodRepresentation
import BGW.Probability.SkorokhodRepresentationTransport
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Representation

/-!
# Lifted Skorokhod couplings

Skorokhod couplings that preserve the joint law of a countable coordinate and a Polish
observation: conditional resampling of the countable coordinate over a given observation
(`exists_countable_resampling`), the lift of weak convergence of the observation marginals
(`exists_tendsto_ae_joint_lift`), and its graph-law form (`exists_tendsto_ae_observed_lift`).
All couplings live on the unit interval with Lebesgue measure. The plane-tree specialization
is `BGW.Tree.ObservationLift`.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical

namespace BGW.Probability

/-! ## Generic countable-coordinate lift -/

/-- Conditional resampling of a countable discrete coordinate over an already chosen
observation. The observation is kept unchanged on the product extension. The conclusion
preserves its entire joint law with C; it does not require J to be a graph law.
This is the supplier used after the existing Polish Skorokhod representation. -/
theorem exists_countable_resampling
    {C S Ω : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (J : ProbabilityMeasure (C × S)) (X : Ω → S) (hX : Measurable X)
    (hLaw : Measure.map X μ = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S)) :
    ∃ K : Ω × unitInterval → C, Measurable K ∧
      Measure.map (fun z => (K z, X z.1))
        (μ.prod (volume : Measure unitInterval)) = (J : Measure (C × S)) := by
  let _ : Nonempty (C × S) := J.nonempty
  let _ : Nonempty C := ⟨(Classical.choice (inferInstance : Nonempty (C × S))).1⟩
  let ρ : Measure (S × C) := Measure.map Prod.swap (J : Measure (C × S))
  have hρfst : ρ.fst = ((J.map Prod.snd : ProbabilityMeasure S) : Measure S) := by
    change Measure.map Prod.fst (Measure.map Prod.swap (J : Measure (C × S))) =
      Measure.map Prod.snd (J : Measure (C × S))
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  obtain ⟨f, hf, hfLaw⟩ :=
    ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  let K : Ω × unitInterval → C := fun z => f (X z.1) z.2
  have hK : Measurable K := hf.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  refine ⟨K, hK, ?_⟩
  apply (MeasurableEquiv.prodComm).measurableEmbedding.map_injective
  change Measure.map Prod.swap (Measure.map (fun z => (K z, X z.1))
    (μ.prod (volume : Measure unitInterval))) = Measure.map Prod.swap (J : Measure (C × S))
  have hF : Measurable (fun z : Ω × unitInterval => (K z, X z.1)) :=
    hK.prodMk (hX.comp measurable_fst)
  have hmap : Measure.map Prod.swap (Measure.map (fun z : Ω × unitInterval =>
      (K z, X z.1)) (μ.prod (volume : Measure unitInterval))) =
      Measure.map (fun z : Ω × unitInterval => (X z.1, K z))
        (μ.prod (volume : Measure unitInterval)) := by
    simpa only [Function.comp_def, Prod.swap_prod_mk] using
      Measure.map_map measurable_swap hF
  rw [hmap]
  change Measure.map (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) _ = _
  ext A hA
  have hXF : Measurable (fun z : Ω × unitInterval => (X z.1, f (X z.1) z.2)) :=
    (hX.comp measurable_fst).prodMk hK
  rw [Measure.map_apply hXF hA, Measure.prod_apply (hA.preimage hXF)]
  change _ = ρ A
  rw [← ρ.disintegrate ρ.condKernel, Measure.compProd_apply hA]
  rw [hρfst, ← hLaw]
  rw [lintegral_map (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA) hX]
  apply lintegral_congr_ae
  filter_upwards with ω
  rw [← hfLaw (X ω)]
  rw [Measure.map_apply hf.of_uncurry_left]
  · rfl
  · exact measurable_prodMk_left hA



/-- Lift weak convergence of the S marginals of joint laws J_n on C × S.
All resampled coordinates and observations live on ([0,1], Lebesgue), all one-index
joint laws are retained, and the observations converge a.s. along the full sequence.
Measurable singleton sets plus countability give the discrete sigma-algebra on C. -/
theorem exists_tendsto_ae_joint_lift
    {C S : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (J : ℕ → ProbabilityMeasure (C × S)) (Q : ProbabilityMeasure S)
    (h : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 Q)) :
    ∃ (K : ℕ → unitInterval → C) (X : ℕ → unitInterval → S) (Y : unitInterval → S),
      (∀ n, Measurable (K n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (fun ω => (K n ω, X n ω)) (volume : Measure unitInterval) =
        (J n : Measure (C × S))) ∧
      Measure.map Y (volume : Measure unitInterval) = (Q : Measure S) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) := by
  let _ : TopologicalSpace C := ⊥
  let _ : DiscreteTopology C := ⟨rfl⟩
  let _ : BorelSpace C := inferInstance
  let _ : PolishSpace C := inferInstance
  obtain ⟨X, Y, hX, hY, hXlaw, hYlaw, hconv⟩ := exists_tendsto_ae_of_tendsto h
  choose K hK hKlaw using fun n => exists_countable_resampling
    (volume : Measure unitInterval) (J n) (X n) (hX n) (hXlaw n)
  let μ : Measure (unitInterval × unitInterval) :=
    (volume : Measure unitInterval).prod volume
  let Z : ℕ → unitInterval × unitInterval → S × (ℕ → C) :=
    fun n z => (X n z.1, fun m => K m z)
  let W : unitInterval × unitInterval → S × (ℕ → C) :=
    fun z => (Y z.1, fun m => K m z)
  have hZ (n : ℕ) : Measurable (Z n) :=
    ((hX n).comp measurable_fst).prodMk (Measurable.of_eval fun m => hK m)
  have hW : Measurable W :=
    (hY.comp measurable_fst).prodMk (Measurable.of_eval fun m => hK m)
  have hconvμ : ∀ᵐ z ∂μ, Tendsto (fun n => X n z.1) atTop (𝓝 (Y z.1)) := by
    exact (measurePreserving_fst (μ := (volume : Measure unitInterval))
      (ν := (volume : Measure unitInterval))).quasiMeasurePreserving.ae hconv
  have hZW : ∀ᵐ z ∂μ, Tendsto (fun n => Z n z) atTop (𝓝 (W z)) := by
    filter_upwards [hconvμ] with z hz
    change Tendsto (fun n => (X n z.1, fun m => K m z)) atTop
      (𝓝 (Y z.1, fun m => K m z))
    exact hz.prodMk_nhds (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (fun m => K m z)) atTop (𝓝 _))
  obtain ⟨Z', W', hZ', hW', hZlaw, hWlaw, hconv'⟩ :=
    exists_tendsto_ae_unitInterval_of_commonSpace μ hZ hW hZW
  let K' : ℕ → unitInterval → C := fun n ω => (Z' n ω).2 n
  let X' : ℕ → unitInterval → S := fun n ω => (Z' n ω).1
  let Y' : unitInterval → S := fun ω => (W' ω).1
  have hK' (n : ℕ) : Measurable (K' n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (hZ' n))
  have hX' (n : ℕ) : Measurable (X' n) := measurable_fst.comp (hZ' n)
  have hY' : Measurable Y' := measurable_fst.comp hW'
  have hKlaw' (n : ℕ) : Measure.map (fun ω => (K' n ω, X' n ω))
      (volume : Measure unitInterval) = (J n : Measure (C × S)) := by
    let p : S × (ℕ → C) → C × S := fun z => (z.2 n, z.1)
    have hp : Measurable p := (measurable_pi_apply n).comp measurable_snd |>.prodMk measurable_fst
    calc
      Measure.map (fun ω => (K' n ω, X' n ω)) volume =
          Measure.map p (Measure.map (Z' n) volume) := by
        rw [Measure.map_map hp (hZ' n)]
        rfl
      _ = Measure.map p (Measure.map (Z n) μ) := by rw [hZlaw n]
      _ = Measure.map (fun z : unitInterval × unitInterval => (K n z, X n z.1)) μ := by
        rw [Measure.map_map hp (hZ n)]
        rfl
      _ = (J n : Measure (C × S)) := hKlaw n
  have hYlaw' : Measure.map Y' volume = (Q : Measure S) := by
    calc
      Measure.map Y' volume = Measure.map Prod.fst (Measure.map W' volume) := by
        rw [Measure.map_map measurable_fst hW']
        rfl
      _ = Measure.map Prod.fst (Measure.map W μ) := by rw [hWlaw]
      _ = Measure.map (Y ∘ Prod.fst) μ := by
        simpa only [Function.comp_def, W] using Measure.map_map measurable_fst hW
      _ = Measure.map Y (Measure.map Prod.fst μ) := by
        rw [Measure.map_map hY measurable_fst]
      _ = Measure.map Y volume := by rw [measurePreserving_fst.map_eq]
      _ = (Q : Measure S) := hYlaw
  refine ⟨K', X', Y', hK', hX', hY', hKlaw', hYlaw', ?_⟩
  filter_upwards [hconv'] with ω hω
  exact continuous_fst.continuousAt.tendsto.comp hω



/-- Graph-law specialization: observe a countable coordinate through measurable
maps g_n into a Polish space. The same joint laws and the graph relations hold on the
coupling, with all graph identities and full-sequence convergence simultaneous a.s.
No measurable inverse to g_n is assumed or concluded. -/
theorem exists_tendsto_ae_observed_lift
    {C S : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (P : ℕ → ProbabilityMeasure C) (g : ℕ → C → S) (hg : ∀ n, Measurable (g n))
    (Q : ProbabilityMeasure S)
    (h : Tendsto (fun n => (P n).map (g n)) atTop (𝓝 Q)) :
    ∃ (K : ℕ → unitInterval → C) (X : ℕ → unitInterval → S) (Y : unitInterval → S),
      (∀ n, Measurable (K n)) ∧ (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (fun ω => (K n ω, X n ω)) (volume : Measure unitInterval) =
        Measure.map (fun c => (c, g n c)) (P n : Measure C)) ∧
      Measure.map Y (volume : Measure unitInterval) = (Q : Measure S) ∧
      (∀ᵐ ω ∂(volume : Measure unitInterval),
        (∀ n, X n ω = g n (K n ω)) ∧
        Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) := by
  let J : ℕ → ProbabilityMeasure (C × S) := fun n => (P n).map (fun c => (c, g n c))
  have hgraph (n : ℕ) : Measurable (fun c => (c, g n c)) := measurable_id.prodMk (hg n)
  have hmarg (n : ℕ) : (J n).map Prod.snd = (P n).map (g n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.snd (Measure.map (fun c => (c, g n c)) (P n : Measure C)) =
      Measure.map (g n) (P n : Measure C)
    rw [Measure.map_map measurable_snd (hgraph n)]
    rfl
  have hJ : Tendsto (fun n => (J n).map Prod.snd) atTop (𝓝 Q) := by
    simpa only [hmarg] using h
  obtain ⟨K, X, Y, hK, hX, hY, hLaw, hYlaw, hconv⟩ :=
    exists_tendsto_ae_joint_lift J Q hJ
  have hrelJ (n : ℕ) : ∀ᵐ z ∂(J n : Measure (C × S)), z.2 = g n z.1 := by
    apply (ae_map_iff (hgraph n).aemeasurable
      (measurableSet_eq_fun measurable_snd ((hg n).comp measurable_fst))).mpr
    exact Eventually.of_forall fun c => rfl
  have hrel (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), X n ω = g n (K n ω) := by
    apply ae_of_ae_map ((hK n).prodMk (hX n)).aemeasurable
      (p := fun z : C × S => z.2 = g n z.1)
    rw [hLaw n]
    exact hrelJ n
  refine ⟨K, X, Y, hK, hX, hY, hLaw, hYlaw, ?_⟩
  filter_upwards [hconv, ae_all_iff.mpr hrel] with ω hconvω hrelω
  exact ⟨hrelω, hconvω⟩

end BGW.Probability
