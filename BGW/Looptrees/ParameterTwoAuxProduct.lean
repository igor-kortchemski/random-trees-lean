/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLoc
import all BGW.Skorokhod.PathLawFamily
import BGW.Probability.SkorokhodRepresentation
import BGW.Probability.WeakConvergence
import BGW.Skorokhod.PolishTightness
public import BGW.StableTrees.StableLocalLaw
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Product-path adapters for the parameter-two limit

Countable-product tightness and local-path coupling helpers.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal Topology
open BGW.Skorokhod BGW.StableTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

private abbrev localHorizon (n : ℕ) : ℝ≥0 :=
  (n : ℝ≥0) + 1

private noncomputable def localCoordinates (f : DLoc) (n : ℕ) : D ((n : ℝ) + 1) ℝ :=
  DLoc.restrict (localHorizon n) f

private theorem isTightMeasureSet_pi_of_tendsto_coordinate
    {α : ℕ → Type*} [∀ n, TopologicalSpace (α n)] [∀ n, MeasurableSpace (α n)]
    [∀ n, PolishSpace (α n)] [∀ n, BorelSpace (α n)]
    (P : ℕ → ProbabilityMeasure (∀ n, α n))
    (htight : ∀ n, IsTightMeasureSet
      (Set.range fun k => ((P k).map (fun x => x n) : Measure (α n)))) :
    IsTightMeasureSet (Set.range fun n => (P n : Measure (∀ n, α n))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have ht (n : ℕ) := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (htight n) (ε / 2 ^ (n + 1))
    (ENNReal.div_pos hε.ne' (by simp))
  choose K hK hbound using ht
  let C : Set (∀ n, α n) := Set.univ.pi K
  refine ⟨C, isCompact_univ_pi hK, ?_⟩
  rintro μ ⟨m, rfl⟩
  have hsub : Cᶜ ⊆ ⋃ n, (fun x : ∀ n, α n => x n) ⁻¹' (K n)ᶜ := by
    intro x hx
    simp only [C, Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
    obtain ⟨n, hn⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hm (n : ℕ) : (P m : Measure (∀ n, α n)) ((fun x => x n) ⁻¹' (K n)ᶜ) ≤
      ε / 2 ^ (n + 1) := by
    have hb := hbound n ((P m).map (fun x => x n) : Measure (α n)) ⟨m, rfl⟩
    change Measure.map (fun x => x n) (P m : Measure (∀ n, α n)) (K n)ᶜ ≤ _ at hb
    rw [Measure.map_apply (measurable_pi_apply n) (hK n).isClosed.measurableSet.compl] at hb
    exact hb
  calc
    (P m : Measure (∀ n, α n)) Cᶜ ≤
        ∑' n, (P m : Measure (∀ n, α n)) ((fun x => x n) ⁻¹' (K n)ᶜ) :=
      (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' n : ℕ, ε / 2 ^ (n + 1) := ENNReal.tsum_le_tsum hm
    _ = ε := by
      simp_rw [ENNReal.div_eq_inv_mul, ENNReal.inv_pow]
      have hs : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
        calc
          _ = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
            congr 1 with n
            rw [pow_succ']
          _ = (2⁻¹ : ℝ≥0∞) * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n :=
            ENNReal.tsum_mul_left
          _ = 1 := by
            rw [ENNReal.tsum_geometric_two,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
      rw [ENNReal.tsum_mul_right, hs, one_mul]

private theorem measurable_localCoordinates : Measurable localCoordinates :=
  Measurable.of_eval fun n => DLoc.measurable_restrict (localHorizon n)

/-- The marginal of a locally finite path law on the horizon `(n : ℝ) + 1`. -/
public noncomputable def localMarginal (μ : ProbabilityMeasure DLoc) (n : ℕ) :
    ProbabilityMeasure (D ((n : ℝ) + 1) ℝ) :=
  μ.map (DLoc.restrict (localHorizon n))

private theorem localMarginal_eq_map_restrict_aux (μ : ProbabilityMeasure DLoc) (n : ℕ) :
    localMarginal μ n = μ.map (DLoc.restrict ((n : ℝ≥0) + 1)) := rfl

/-- Expose the local marginal as the restriction pushforward of an arbitrary path law. -/
public theorem localMarginal_eq_map_restrict (μ : ProbabilityMeasure DLoc) (n : ℕ) :
    localMarginal μ n = μ.map (DLoc.restrict ((n : ℝ≥0) + 1)) :=
  localMarginal_eq_map_restrict_aux μ n

/-- At index two, local marginals agree with the corresponding stable process laws. -/
public theorem localMarginal_stableLocalLaw_two (n : ℕ) :
    localMarginal (stableLocalLaw 2) n = stableProcessLaw 2 ((n : ℝ) + 1) := by
  exact stableLocalLaw_restrict (by norm_num : 1 < (2 : ℝ) ∧ (2 : ℝ) ≤ 2) (by positivity)

private theorem map_finset_restrict_localCoordinates (μ : ProbabilityMeasure DLoc)
    (J : Finset ℕ) :
    Measure.map (J.restrict) ((μ.map localCoordinates : ProbabilityMeasure
      (∀ n : ℕ, D ((n : ℝ) + 1) ℝ)) : Measure (∀ n : ℕ, D ((n : ℝ) + 1) ℝ)) =
      BGW.Skorokhod.maxIndexLaw (fun n : ℕ => (n : ℝ) + 1) strictMono_succHorizon
        (localMarginal μ) J := by
  classical
  let N := J.sup id
  let r : D ((N : ℝ) + 1) ℝ → (j : J) → D ((j : ℕ) + 1) ℝ := fun f j =>
    BGW.Skorokhod.restrict (strictMono_succHorizon.monotone
      (Finset.le_sup (f := id) j.2)) f
  have hr : Measurable r := Measurable.of_eval fun j =>
    BGW.Skorokhod.measurable_restrict
      (strictMono_succHorizon.monotone (Finset.le_sup (f := id) j.2))
  have hfun : J.restrict ∘ localCoordinates = r ∘ DLoc.restrict (localHorizon N) := by
    funext f j
    exact (DLoc.restrict_restrict (show localHorizon j ≤ localHorizon N by
      change (j : ℝ) + 1 ≤ (N : ℝ) + 1
      have hj : (j : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := id) j.2 : j.val ≤ N)
      linarith) f).symm
  change Measure.map J.restrict (Measure.map localCoordinates (μ : Measure DLoc)) = _
  rw [Measure.map_map (Finset.measurable_restrict J) measurable_localCoordinates, hfun]
  exact (Measure.map_map hr (DLoc.measurable_restrict (localHorizon N))).symm

private theorem tendsto_localCoordinates_of_tendsto_restrict
    (μ : ℕ → ProbabilityMeasure DLoc) (ν : ProbabilityMeasure DLoc)
    (hlim : ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (DLoc.restrict T)) atTop
      (𝓝 (ν.map (DLoc.restrict T))))
    (hcont : ∀ n : ℕ, ∀ᵐ g : D ((n : ℝ) + 1) ℝ
      ∂(localMarginal ν n : Measure (D ((n : ℝ) + 1) ℝ)),
      g ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) ((n : ℝ) + 1), ℝ) → _)) :
    Tendsto (fun n => (μ n).map localCoordinates) atTop (𝓝 (ν.map localCoordinates)) := by
  let b : ℕ → ℝ := fun n => (n : ℝ) + 1
  let _ (n : ℕ) : PolishSpace (D (b n) ℝ) := by dsimp [b]; infer_instance
  let _ : PolishSpace (∀ n : ℕ, D (b n) ℝ) := inferInstance
  let _ : TopologicalSpace.SeparableSpace (∀ n : ℕ, D (b n) ℝ) := inferInstance
  let P : ℕ → ProbabilityMeasure (∀ n, D (b n) ℝ) := fun n => (μ n).map localCoordinates
  let Q : ProbabilityMeasure (∀ n, D (b n) ℝ) := ν.map localCoordinates
  change Tendsto P atTop (𝓝 Q)
  have hcoordlim (n : ℕ) : Tendsto (fun k => (P k).map (fun x => x n)) atTop
      (𝓝 (Q.map (fun x => x n))) := by
    have hm : Measurable (fun x : ∀ n, D (b n) ℝ => x n) := measurable_pi_apply n
    have hH : ((localHorizon n : ℝ≥0) : ℝ) = b n := rfl
    have heq (ρ : ProbabilityMeasure DLoc) : (ρ.map localCoordinates).map
        (fun x : ∀ n : ℕ, D (b n) ℝ => x n) = ρ.map (DLoc.restrict (localHorizon n)) := by
      apply Subtype.ext
      exact Measure.map_map hm measurable_localCoordinates
    dsimp [b, localHorizon] at hm hH heq ⊢
    have hstart : (fun k => (P k).map (fun x => x n)) =
        (fun k => (μ k).map (DLoc.restrict (localHorizon n))) := by
      funext k
      exact heq (μ k)
    have hfinish : Q.map (fun x => x n) = ν.map (DLoc.restrict (localHorizon n)) := heq ν
    rw [hstart, hfinish]
    exact hlim (localHorizon n)
  have htight : IsTightMeasureSet
      (Set.range fun n => (P n : Measure (∀ n, D (b n) ℝ))) := by
    apply isTightMeasureSet_pi_of_tendsto_coordinate P
    intro n
    let R : ℕ → ProbabilityMeasure (D (b n) ℝ) := fun k => (P k).map (fun x => x n)
    let L : ProbabilityMeasure (D (b n) ℝ) := Q.map (fun x => x n)
    have hc : IsCompact (insert L (Set.range R)) := (hcoordlim n).isCompact_insert_range
    have ht := (BGW.Skorokhod.isTightMeasureSet_iff_isCompact_closure_D
      (insert L (Set.range R))).2 (by rw [hc.isClosed.closure_eq]; exact hc)
    apply ht.subset
    rintro _ ⟨k, rfl⟩
    exact ⟨R k, mem_insert_of_mem _ (mem_range_self k), rfl⟩
  have hK : IsCompact (closure (Set.range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert htight using 1
    ext μ
    simp
  let _ : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (∀ n : ℕ, D (b n) ℝ)) :=
    instMetrizableSpaceProbabilityMeasure (∀ n : ℕ, D (b n) ℝ)
  apply Filter.tendsto_of_subseq_tendsto
  intro φ hφ
  obtain ⟨R, _hRmem, ψ, hψ, hR⟩ := hK.tendsto_subseq
    (x := fun n => P (φ n)) (fun n => subset_closure ⟨φ n, rfl⟩)
  have hRQ : R = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    let F : ∀ J : Finset ℕ, Measure ((j : J) → D (b j) ℝ) :=
      BGW.Skorokhod.maxIndexLaw b strictMono_succHorizon (localMarginal ν)
    have hfinite (J : Finset ℕ) : IsFiniteMeasure (F J) := by
      let N := J.sup id
      let r : D (b N) ℝ → (j : J) → D (b j) ℝ := fun f j =>
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone
          (Finset.le_sup (f := id) j.2)) f
      have hr : Measurable r := Measurable.of_eval fun j =>
        BGW.Skorokhod.measurable_restrict
          (strictMono_succHorizon.monotone (Finset.le_sup (f := id) j.2))
      dsimp [b, localHorizon] at r hr ⊢
      let Q : ProbabilityMeasure ((j : J) → D (b j) ℝ) := (localMarginal ν N).map r
      change IsFiniteMeasure (Measure.map r (localMarginal ν N : Measure _))
      change IsFiniteMeasure (Q : Measure ((j : J) → D (b j) ℝ))
      infer_instance
    let _ (J : Finset ℕ) : IsFiniteMeasure (F J) := hfinite J
    apply IsProjectiveLimit.unique (P := F) (μ := (R : Measure (∀ n, D (b n) ℝ)))
      (ν := (Q : Measure (∀ n, D (b n) ℝ)))
    · intro J
      let N := J.sup id
      let r : D (b N) ℝ → (j : J) → D (b j) ℝ := fun f j =>
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone
          (Finset.le_sup (f := id) j.2)) f
      have hr : Measurable r := Measurable.of_eval fun j =>
        BGW.Skorokhod.measurable_restrict
          (strictMono_succHorizon.monotone (Finset.le_sup (f := id) j.2))
      dsimp [b, localHorizon] at r hr ⊢
      have hrc : ∀ᵐ g ∂(localMarginal ν N : Measure _), ContinuousAt r g := by
        have hg := hcont N
        filter_upwards [hg] with g hg
        obtain ⟨e, rfl⟩ := hg
        apply continuousAt_pi.mpr
        intro j
        exact continuousAt_restrict (show 0 ≤ b j by dsimp [b]; positivity)
          (strictMono_succHorizon.monotone (Finset.le_sup (f := id) j.2)) e.continuous.continuousAt
      have hl := (hlim (localHorizon N)).comp (hφ.comp hψ.tendsto_atTop)
      have hm := BGW.Probability.tendsto_map_of_ae_continuousAt hl (fun _ => hr.aemeasurable) hrc
      have heq (ρ : ProbabilityMeasure DLoc) : (ρ.map localCoordinates).map J.restrict =
          (localMarginal ρ N).map r := by
        apply Subtype.ext
        exact map_finset_restrict_localCoordinates ρ J
      have hm' : Tendsto (fun n => ((P (φ (ψ n))).map J.restrict)) atTop
          (𝓝 (Q.map J.restrict)) := by
        have hstart : (fun n => ((P (φ (ψ n))).map J.restrict)) =
            (fun n => (((μ (φ (ψ n))).map (DLoc.restrict (localHorizon N))).map r)) := by
          funext n
          exact heq (μ (φ (ψ n)))
        have hfinish : Q.map J.restrict = (ν.map (DLoc.restrict (localHorizon N))).map r := heq ν
        rw [hstart, hfinish]
        simpa only [Function.comp_apply] using hm
      have hRm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hR
        (Finset.continuous_restrict J)
      have hQ : Measure.map J.restrict (Q : Measure (∀ n : ℕ, D (b n) ℝ)) = F J :=
        map_finset_restrict_localCoordinates ν J
      have heqR : R.map J.restrict = Q.map J.restrict := tendsto_nhds_unique hRm hm'
      exact (congrArg (fun ρ : ProbabilityMeasure ((j : J) → D (b j) ℝ) =>
        (ρ : Measure ((j : J) → D (b j) ℝ))) heqR).trans hQ
    · intro J
      exact map_finset_restrict_localCoordinates ν J
  exact ⟨ψ, hRQ ▸ hR⟩

private noncomputable def localProjection (x : ∀ n : ℕ, D ((n : ℝ) + 1) ℝ) : DLoc :=
  DLoc.measurableEquivCompatible.symm
    (BGW.Skorokhod.liftCompatible (fun n : ℕ => (n : ℝ) + 1) strictMono_succHorizon x)

private theorem measurable_localProjection : Measurable localProjection :=
  DLoc.measurableEquivCompatible.measurable_invFun.comp
    (BGW.Skorokhod.measurable_liftCompatible _ _)

private theorem localCompatible_localCoordinates (f : DLoc) (n : ℕ) :
    BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ n))
      (localCoordinates f (n + 1)) = localCoordinates f n := by
  have hle : localHorizon n ≤ localHorizon (n + 1) := by
    change (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1
    norm_num
  exact DLoc.restrict_restrict hle f

private theorem localProjection_localCoordinates (f : DLoc) :
    localProjection (localCoordinates f) = f := by
  classical
  unfold localProjection
  apply DLoc.measurableEquivCompatible.injective
  rw [MeasurableEquiv.apply_symm_apply]
  change BGW.Skorokhod.liftCompatible (fun n : ℕ => (n : ℝ) + 1)
    strictMono_succHorizon (localCoordinates f) = DLoc.toCompatible f
  apply Subtype.ext
  funext n
  unfold BGW.Skorokhod.liftCompatible
  split_ifs with h
  · rfl
  · exact (h (localCompatible_localCoordinates f)).elim

private theorem restrict_localProjection (x : ∀ n : ℕ, D ((n : ℝ) + 1) ℝ)
    (hx : ∀ n, BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ n))
      (x (n + 1)) = x n) (n : ℕ) :
    DLoc.restrict (localHorizon n) (localProjection x) = x n := by
  classical
  apply BGW.Skorokhod.ext
  intro t
  let p := BGW.Skorokhod.liftCompatible (fun n : ℕ => (n : ℝ) + 1)
    strictMono_succHorizon x
  have hp : p.1 = x := by
    dsimp [p]
    unfold BGW.Skorokhod.liftCompatible
    split_ifs with h
    · rfl
    · exact (h hx).elim
  change DLoc.eval (⟨t, t.2.1⟩ : ℝ≥0) (localProjection x) = x n t
  change DLoc.eval (⟨t, t.2.1⟩ : ℝ≥0) (DLoc.glue p) = x n t
  rw [← hp]
  exact DLoc.restrict_glue p n t

/-- If every finite-horizon restriction converges weakly and the limit law is supported almost
surely on continuous paths on each integer horizon, then there is a common coupling with almost
sure uniform convergence on every compact horizon. -/
public theorem exists_uniform_coupling_DLoc_of_tendsto_restrict
    (μ : ℕ → ProbabilityMeasure DLoc) (ν : ProbabilityMeasure DLoc)
    (hlim : ∀ T : ℝ≥0, Tendsto (fun n => (μ n).map (DLoc.restrict T)) atTop
      (𝓝 (ν.map (DLoc.restrict T))))
    (hcont : ∀ n : ℕ, ∀ᵐ g : D ((n : ℝ) + 1) ℝ
      ∂(localMarginal ν n : Measure (D ((n : ℝ) + 1) ℝ)),
      g ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) ((n : ℝ) + 1), ℝ) → _)) :
    ∃ (X : ℕ → unitInterval → DLoc) (Y : unitInterval → DLoc),
      (∀ n, Measurable (X n)) ∧ Measurable Y ∧
      (∀ n, Measure.map (X n) (volume : Measure unitInterval) = (μ n : Measure DLoc)) ∧
      Measure.map Y (volume : Measure unitInterval) = (ν : Measure DLoc) ∧
      ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ T : ℝ≥0,
        Tendsto (fun n => ⨆ t : Set.Icc (0 : ℝ) (T : ℝ),
          dist (DLoc.restrict T (X n ω) t) (DLoc.restrict T (Y ω) t)) atTop (𝓝 0) := by
  have hjoint := tendsto_localCoordinates_of_tendsto_restrict μ ν hlim hcont
  obtain ⟨Z, W, hZm, hWm, hZlaw, hWlaw, hZW⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hjoint
  have htransport (ρ : ProbabilityMeasure DLoc) :
      Measure.map localProjection ((ρ.map localCoordinates : ProbabilityMeasure
        (∀ n : ℕ, D ((n : ℝ) + 1) ℝ)) : Measure _) = (ρ : Measure DLoc) := by
    change Measure.map localProjection (Measure.map localCoordinates (ρ : Measure DLoc)) = _
    rw [Measure.map_map measurable_localProjection measurable_localCoordinates]
    have heq : localProjection ∘ localCoordinates = id := by
      funext f
      exact localProjection_localCoordinates f
    rw [heq, Measure.map_id]
  let X : ℕ → unitInterval → DLoc := fun n ω => localProjection (Z n ω)
  let Y : unitInterval → DLoc := fun ω => localProjection (W ω)
  have hXm (n : ℕ) : Measurable (X n) := measurable_localProjection.comp (hZm n)
  have hYm : Measurable Y := measurable_localProjection.comp hWm
  have hXlaw (n : ℕ) : Measure.map (X n) (volume : Measure unitInterval) =
      (μ n : Measure DLoc) := by
    rw [show Measure.map (X n) (volume : Measure unitInterval) =
      Measure.map localProjection (Measure.map (Z n) (volume : Measure unitInterval)) from
        (Measure.map_map measurable_localProjection (hZm n)).symm]
    rw [hZlaw n]
    exact htransport (μ n)
  have hYlaw : Measure.map Y (volume : Measure unitInterval) = (ν : Measure DLoc) := by
    rw [show Measure.map Y (volume : Measure unitInterval) =
      Measure.map localProjection (Measure.map W (volume : Measure unitInterval)) from
        (Measure.map_map measurable_localProjection hWm).symm]
    rw [hWlaw]
    exact htransport ν
  refine ⟨X, Y, hXm, hYm, hXlaw, hYlaw, ?_⟩
  have hgoodZ (n : ℕ) : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k : ℕ,
      BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
        (Z n ω (k + 1)) = Z n ω k := by
    have hs : ∀ᵐ x ∂(Measure.map localCoordinates (μ n : Measure DLoc)), ∀ k : ℕ,
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
          (x (k + 1)) = x k := by
      apply (ae_map_iff measurable_localCoordinates.aemeasurable
        (BGW.Skorokhod.measurableSet_compatible
        (fun n : ℕ => (n : ℝ) + 1) strictMono_succHorizon)).2
      exact Eventually.of_forall localCompatible_localCoordinates
    have hsmap : ∀ᵐ x ∂(Measure.map (Z n) (volume : Measure unitInterval)), ∀ k : ℕ,
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
          (x (k + 1)) = x k := by
      rw [hZlaw n]
      exact hs
    exact ae_of_ae_map (hZm n).aemeasurable hsmap
  have hgoodW : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k : ℕ,
      BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
        (W ω (k + 1)) = W ω k := by
    have hs : ∀ᵐ x ∂(Measure.map localCoordinates (ν : Measure DLoc)), ∀ k : ℕ,
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
          (x (k + 1)) = x k := by
      apply (ae_map_iff measurable_localCoordinates.aemeasurable
        (BGW.Skorokhod.measurableSet_compatible
        (fun n : ℕ => (n : ℝ) + 1) strictMono_succHorizon)).2
      exact Eventually.of_forall localCompatible_localCoordinates
    have hsmap : ∀ᵐ x ∂(Measure.map W (volume : Measure unitInterval)), ∀ k : ℕ,
        BGW.Skorokhod.restrict (strictMono_succHorizon.monotone (Nat.le_succ k))
          (x (k + 1)) = x k := by
      rw [hWlaw]
      exact hs
    exact ae_of_ae_map hWm.aemeasurable hsmap
  have hgoodWc : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ k : ℕ,
      W ω k ∈ Set.range (ofContinuous : C(Set.Icc (0 : ℝ) ((k : ℝ) + 1), ℝ) → _) := by
    apply ae_all_iff.mpr
    intro k
    have hs := hcont k
    have heval : Measurable (fun x : ∀ n : ℕ, D ((n : ℝ) + 1) ℝ => x k) :=
      measurable_pi_apply k
    have hwk : Measure.map (fun ω => W ω k) (volume : Measure unitInterval) =
        (localMarginal ν k : Measure (D ((k : ℝ) + 1) ℝ)) := by
      rw [show Measure.map (fun ω => W ω k) (volume : Measure unitInterval) =
        Measure.map (fun x : ∀ n : ℕ, D ((n : ℝ) + 1) ℝ => x k)
          (Measure.map W (volume : Measure unitInterval)) from
            (Measure.map_map heval hWm).symm]
      rw [hWlaw]
      change Measure.map (fun x : ∀ n : ℕ, D ((n : ℝ) + 1) ℝ => x k)
        (Measure.map localCoordinates (ν : Measure DLoc)) = _
      exact Measure.map_map heval measurable_localCoordinates
    rw [← hwk] at hs
    exact ae_of_ae_map (heval.comp hWm).aemeasurable hs
  filter_upwards [hZW, ae_all_iff.mpr hgoodZ, hgoodW, hgoodWc] with ω hconv hZc hWc hWcont
  intro T
  let k : ℕ := ⌈(T : ℝ)⌉₊
  obtain ⟨e, he⟩ := hWcont k
  have hcoord : Tendsto (fun n => Z n ω k) atTop (𝓝 (W ω k)) :=
    (tendsto_pi_nhds.mp hconv) k
  rw [← he] at hcoord
  have hu : Tendsto (fun n => ⨆ t, dist (Z n ω k t) (e t)) atTop (𝓝 0) :=
    tendsto_iSup_dist_of_tendsto_ofContinuous hcoord
  let C : Set.Icc (0 : ℝ) (T : ℝ) → Set.Icc (0 : ℝ) ((k : ℝ) + 1) := fun t =>
    ⟨t, t.2.1, by
      have hceil : (T : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
      have htT : (t : ℝ) ≤ (T : ℝ) := t.2.2
      change (t : ℝ) ≤ (k : ℝ) + 1
      linarith⟩
  have hpoint (n : ℕ) (t : Set.Icc (0 : ℝ) (T : ℝ)) :
      DLoc.restrict T (X n ω) t = Z n ω k (C t) := by
    have hh := congrArg (fun g : D ((k : ℝ) + 1) ℝ => g (C t))
      (restrict_localProjection (Z n ω) (hZc n) k)
    exact hh
  have hpointY (t : Set.Icc (0 : ℝ) (T : ℝ)) :
      DLoc.restrict T (Y ω) t = e (C t) := by
    have hh := congrArg (fun g : D ((k : ℝ) + 1) ℝ => g (C t))
      (restrict_localProjection (W ω) hWc k)
    rw [← he] at hh
    exact hh
  simp_rw [hpoint, hpointY]
  let _ : Nonempty (Set.Icc (0 : ℝ) (T : ℝ)) := ⟨⟨0, by simp⟩⟩
  apply squeeze_zero (fun n => ?_)
    (fun n => ?_) hu
  · have hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ) (T : ℝ) =>
        dist (Z n ω k (C t)) (e (C t))) := by
      exact (bddAbove_range_dist (Z n ω k) (ofContinuous e) (OrderIso.refl _)).mono
        (by rintro _ ⟨t, rfl⟩; exact ⟨C t, rfl⟩)
    exact le_ciSup_of_le hb ⟨0, by simp⟩ dist_nonneg
  · apply ciSup_le
    intro t
    exact le_ciSup (bddAbove_range_dist (Z n ω k) (ofContinuous e) (OrderIso.refl _)) (C t)

end BGW.Looptrees.LooptreeBrownianLimit
