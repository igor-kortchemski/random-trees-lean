/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Fragmentation.BrownianCutDistanceLawAuxInput

/-!
# The labelling bridge for annealed Cayley observables

The Poisson–Cayley correspondence transfers relabelling-invariant distance observables
from uniform Cayley trees to size-conditioned Poisson plane trees.
-/

@[expose] public section

namespace BGW.Fragmentation.BrownianCutDistanceLaw.Annealed

open BGW BGW.PlaneTree BGW.Combinatorics BGW.Combinatorics.PoissonCayley
open BGW.Combinatorics.CayleyPairDistance
open MeasureTheory ProbabilityTheory Filter Set
open BGW.ContinuumTrees.FiniteTree BGW.MetricMeasure
open scoped BigOperators ENNReal NNReal BGW.Combinatorics.CayleyPairDistance

noncomputable section

/-- Discrete measurable structure on finite plane trees. -/
local instance : MeasurableSpace PlaneTree := ⊤

/-- Every singleton plane tree is measurable. -/
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

/-- Real matrix of plane-tree distances, using the root at entries selected by `none`. -/
def planeMarkedMatrix (n : ℕ) {m k : ℕ} (a : Fin k → Option (Fin m))
    (p : PlaneTree × (Fin m → unitInterval)) : Fin k → Fin k → ℝ :=
  fun i j => dist ((a i).elim (root p.1) (fun l => sampleVertex p.1 (p.2 l)))
    ((a j).elim (root p.1) (fun l => sampleVertex p.1 (p.2 l))) / Real.sqrt n

/-- The plane matrix is measurable on the discrete tree and its finite uniform time coordinates. -/
theorem measurable_planeMarkedMatrix (n : ℕ) {m k : ℕ} (a : Fin k → Option (Fin m)) :
    Measurable (planeMarkedMatrix n a) := by
  apply measurable_from_prod_countable_right
  intro t
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hi (l : Fin k) : Measurable (fun v : Fin m → unitInterval =>
      (a l).elim (root t) (fun u => sampleVertex t (v u))) := by
    cases a l with
    | none => exact measurable_const
    | some u => exact (measurable_sampleVertex t).comp (measurable_pi_apply u)
  exact ((hi i).dist (hi j)).div_const _

private theorem map_prod_eq_bind {X U Y : Type*} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (μ : Measure X) (ν : Measure U) [SFinite ν]
    (F : X × U → Y) (hF : Measurable F) :
    (μ.prod ν).map F = μ.bind (fun x => ν.map (fun u => F (x, u))) := by
  have hM : Measurable (fun x => ν.map (fun u => F (x, u))) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he (x : X) : (ν.map (fun u => F (x, u))) A = ν (Prod.mk x ⁻¹' (F ⁻¹' A)) :=
      Measure.map_apply (hF.comp measurable_prodMk_left) hA
    change Measurable (fun x => (ν.map (fun u => F (x, u))) A)
    simp only [he]
    exact measurable_measure_prodMk_left (ν := ν) (hF hA)
  ext1 A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), Measure.bind_apply hA hM.aemeasurable]
  congr 1
  funext x
  exact (Measure.map_apply (hF.comp measurable_prodMk_left) hA).symm

private theorem map_mass_labelling {n : ℕ} (x : LabelledPlaneTree n) :
    (mass x.1.1).toMeasure.map x.2.1 =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
  apply Measure.ext_of_singleton
  intro i
  have hL : Measurable x.2.1 := measurable_of_countable _
  rw [Measure.map_apply hL (measurableSet_singleton i),
    show (x.2.1 : x.1.1.Vertex → Fin n) ⁻¹' {i} = {x.2.1.symm i} by
      ext u
      simp [Equiv.eq_symm_apply], mass_singleton, x.1.2,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private theorem map_labelled_samples {n m : ℕ} (x : LabelledPlaneTree n) :
    (Measure.pi (fun _ : Fin m => (volume : Measure unitInterval))).map
        (fun v (l : Fin m) => x.2.1 (sampleVertex x.1.1 (v l))) =
      Measure.pi (fun _ : Fin m => Measure.uniformOfFinset (Finset.univ : Finset (Fin n))) := by
  have hL : Measurable x.2.1 := measurable_of_countable _
  have hs : Measurable (sampleVertex x.1.1) := measurable_sampleVertex _
  have he : (volume : Measure unitInterval).map (x.2.1 ∘ sampleVertex x.1.1) =
      Measure.uniformOfFinset (Finset.univ : Finset (Fin n)) := by
    rw [← Measure.map_map hL hs, map_sampleVertex_volume, map_mass_labelling x]
  exact (Measure.pi_map_pi (μ := fun _ : Fin m => (volume : Measure unitInterval))
    (f := fun _ => x.2.1 ∘ sampleVertex x.1.1) (fun _ => (hL.comp hs).aemeasurable)).trans
      (congrArg Measure.pi (funext fun _ => he))

private theorem iso_dist_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (hG : G.Connected) (a b : V) : H.dist (f a) (f b) = G.dist a b := by
  have hH : H.Connected := f.connected_iff.mp hG
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    calc H.dist (f a) (f b) ≤ (p.map f.toHom).length := SimpleGraph.dist_le _
      _ = G.dist a b := by rw [SimpleGraph.Walk.length_map, hp]
  · obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist (f a) (f b)
    calc G.dist a b = G.dist (f.symm (f a)) (f.symm (f b)) := by simp
      _ ≤ (p.map f.symm.toHom).length := SimpleGraph.dist_le _
      _ = H.dist (f a) (f b) := by rw [SimpleGraph.Walk.length_map, hp]

private theorem scaledDist_labelling {n : ℕ} (x : LabelledPlaneTree n) (i j : Fin n) :
    scaledCayleyDistance (forgetPlaneOrder x) i j =
      dist (x.2.1.symm i) (x.2.1.symm j) / Real.sqrt n := by
  unfold scaledCayleyDistance
  rw [← vertexGraph_dist_cast]
  congr 2
  exact (iso_dist_eq (SimpleGraph.Iso.comap x.2.1.symm x.1.1.vertexGraph)
    (forgetPlaneOrder x).2.connected i j).symm

/-- Relabel the uniform plane-tree samples and discard the independent clocks. -/
theorem cayleyMatrixLaw_eq_plane {n m k : ℕ} (hn : 0 < n) (a : Fin k → Option (Fin m)) :
    (cayleyMarkedInputLaw hn m).toMeasure.map (fun (x : CayleyMarkedInput n m) i j =>
      scaledCayleyDistance x.1 ((a i).elim ⟨0, hn⟩ x.2.1) ((a j).elim ⟨0, hn⟩ x.2.1)) =
    ((LocallyFinite.sizeConditionedPlaneTreeLaw (poissonMeasure 1) n).prod
      (Measure.pi (fun _ : Fin m => (volume : Measure unitInterval)))).map
        (planeMarkedMatrix n a) := by
  let R (y : LabelledTree n × (Fin m → Fin n)) : Fin k → Fin k → ℝ :=
    fun i j => scaledCayleyDistance y.1 ((a i).elim ⟨0, hn⟩ y.2) ((a j).elim ⟨0, hn⟩ y.2)
  let π : CayleyMarkedInput n m → LabelledTree n × (Fin m → Fin n) :=
    Prod.map id Prod.fst
  have hR : Measurable R := measurable_of_countable _
  have hπ : Measurable π := measurable_id.prodMap measurable_fst
  have hr : 0 < 1 / Real.sqrt (n : ℝ) := by positivity
  let := isProbabilityMeasure_cayleyClockSourceLaw n hr
  change (cayleyMarkedInputMeasure n m).map (R ∘ π) = _
  rw [← Measure.map_map hR hπ]
  unfold cayleyMarkedInputMeasure π
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst,
    Measure.map_id, Measure.map_fst_prod, measure_univ, one_smul,
    map_prod_eq_bind _ _ R hR,
    map_prod_eq_bind _ _ _ (measurable_planeMarkedMatrix n a)]
  apply cayleyObservables_eq_mixture
  intro x
  have hL : Measurable (fun (v : Fin m → unitInterval) l =>
      x.2.1 (sampleVertex x.1.1 (v l))) :=
    Measurable.of_eval fun l => ((measurable_of_countable x.2.1).comp
      (measurable_sampleVertex _)).comp (measurable_pi_apply l)
  have hRx : Measurable (fun u => R (forgetPlaneOrder x, u)) :=
    hR.comp measurable_prodMk_left
  rw [← map_labelled_samples (m := m) x, Measure.map_map hRx hL]
  congr 1
  funext v i j
  change scaledCayleyDistance (forgetPlaneOrder x) _ _ = _
  rw [scaledDist_labelling]
  have h (l : Fin k) : x.2.1.symm ((a l).elim ⟨0, hn⟩
      (fun u => x.2.1 (sampleVertex x.1.1 (v u)))) =
      (a l).elim (root x.1.1) (fun u => sampleVertex x.1.1 (v u)) := by
    cases a l with
    | none =>
        change x.2.1.symm ⟨0, hn⟩ = root x.1.1
        exact (x.2.1.symm_apply_eq).2 x.2.2.symm
    | some u => exact x.2.1.symm_apply_apply _
  rw [h i, h j]
  rfl

end

end BGW.Fragmentation.BrownianCutDistanceLaw.Annealed
