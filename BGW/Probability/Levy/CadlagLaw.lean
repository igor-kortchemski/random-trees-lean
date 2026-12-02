/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Skorokhod.DLoc
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import BGW.Probability.Levy.CompactCadlagLaw
import BGW.Skorokhod.MeasurableLaws

/-!
# Càdlàg realization of convolution semigroups

Every continuous real convolution semigroup determines a zero-start probability law on local
càdlàg paths. Increments over arbitrary finite subdivisions are independent, and the increment
from `s` to `t` has law `ν (t - s)` whenever `s ≤ t`. Neither a Lévy exponent nor a previously
regularized path is needed for this realization statement.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory
open BGW.Skorokhod

namespace BGW.Probability.Levy

private abbrev horizon (n : ℕ) : ℝ := (n : ℝ) + 1

private abbrev nnHorizon (n : ℕ) : ℝ≥0 := ⟨horizon n, by unfold horizon; positivity⟩

private def horizonTime {n : ℕ} (t : Icc (0 : ℝ) (horizon n)) : ℝ≥0 :=
  ⟨t, t.2.1⟩

private def WithinHorizonLaw (ν : ℝ≥0 → ProbabilityMeasure ℝ) (n : ℕ)
    (P : ProbabilityMeasure (D (horizon n) ℝ)) : Prop :=
  (P : Measure (D (horizon n) ℝ)).map
    (fun p => p ⟨0, le_rfl, by unfold horizon; positivity⟩) = Measure.dirac 0 ∧
    HasIndepIncrements (fun t (p : D (horizon n) ℝ) => p t) (P : Measure (D (horizon n) ℝ)) ∧
    ∀ s t : Icc (0 : ℝ) (horizon n), s ≤ t →
      (P : Measure (D (horizon n) ℝ)).map (fun p => p t - p s) =
        (ν (horizonTime t - horizonTime s) : Measure ℝ)

private theorem glueHorizonLaws (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hex : ∃ P : ∀ n, ProbabilityMeasure (D (horizon n) ℝ),
      (∀ n, WithinHorizonLaw ν n (P n)) ∧
      ∀ n, (P (n + 1)).map (restrict (strictMono_succHorizon.monotone (Nat.le_succ n))) = P n) :
    ∃ μ : ProbabilityMeasure DLoc,
      (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0 ∧
      HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc) ∧
      ∀ s t, s ≤ t →
        (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) = (ν (t - s) : Measure ℝ) := by
  obtain ⟨P, hlaw, hcompatible⟩ := hex
  obtain ⟨Q, hQ, -⟩ := exists_unique_compatiblePathLaw
    horizon strictMono_succHorizon (fun n => by unfold horizon; positivity) P hcompatible
  let μ := Q.map DLoc.measurableEquivCompatible.symm
  have hmap (n : ℕ) :
      (μ : Measure DLoc).map (DLoc.restrict (nnHorizon n)) =
        (P n : Measure (D (horizon n) ℝ)) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map (DLoc.measurable_restrict (nnHorizon n))
      DLoc.measurableEquivCompatible.symm.measurable]
    have hcoord : DLoc.restrict (nnHorizon n) ∘ DLoc.measurableEquivCompatible.symm =
        CompatiblePaths.coord n := by
      funext p
      ext t
      exact DLoc.restrict_glue p n t
    rw [hcoord]
    exact hQ n
  have htest (n : ℕ) {E : Type} [MeasurableSpace E] (f : D (horizon n) ℝ → E)
      (hf : Measurable f) :
      (μ : Measure DLoc).map
        (f ∘ DLoc.restrict (nnHorizon n)) =
          (P n : Measure (D (horizon n) ℝ)).map f := by
    rw [← Measure.map_map hf (DLoc.measurable_restrict (nnHorizon n))]
    exact congrArg (fun law : Measure (D (horizon n) ℝ) => law.map f) (hmap n)
  have hbound (t : ℝ≥0) : (t : ℝ) ≤ horizon ⌈(t : ℝ)⌉₊ :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨μ, ?_, ?_, ?_⟩
  · exact (htest 0 _ (BGW.Skorokhod.measurable_eval _)).trans (hlaw 0).1
  · intro k t ht
    let n := ⌈(t (Fin.last k) : ℝ)⌉₊
    let v (i : Fin (k + 1)) : Icc (0 : ℝ) (horizon n) :=
      ⟨t i, (t i).2, (show (t i : ℝ) ≤ (t (Fin.last k) : ℝ) from
        ht (Fin.le_last i)).trans (hbound (t (Fin.last k)))⟩
    have hv : Monotone v := fun _ _ hij => ht hij
    have hmeas (i : Fin k) : Measurable (fun p : D (horizon n) ℝ =>
        p (v i.succ) - p (v i.castSucc)) :=
      (BGW.Skorokhod.measurable_eval _).sub (BGW.Skorokhod.measurable_eval _)
    have hm (i : Fin k) : Measurable (fun p : DLoc => p.1 (t i.succ) - p.1 (t i.castSucc)) :=
      (DLoc.measurable_eval _).sub (DLoc.measurable_eval _)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    have hpi := ((hlaw n).2.1 k v hv).map_fun_eq_pi_map (fun i => (hmeas i).aemeasurable)
    refine (htest n _ (Measurable.of_eval hmeas)).trans (hpi.trans ?_)
    congr 1
    funext i
    exact (htest n _ (hmeas i)).symm
  · intro s t hst
    let n := ⌈(t : ℝ)⌉₊
    let vs : Icc (0 : ℝ) (horizon n) :=
      ⟨s, s.2, (show (s : ℝ) ≤ t from hst).trans (hbound t)⟩
    let vt : Icc (0 : ℝ) (horizon n) := ⟨t, t.2, hbound t⟩
    exact (htest n _
      ((BGW.Skorokhod.measurable_eval vt).sub (BGW.Skorokhod.measurable_eval vs))).trans
      ((hlaw n).2.2 vs vt hst)

private theorem withinHorizonLaw_unique (ν : ℝ≥0 → ProbabilityMeasure ℝ) (n : ℕ)
    {P Q : ProbabilityMeasure (D (horizon n) ℝ)}
    (hP : WithinHorizonLaw ν n P) (hQ : WithinHorizonLaw ν n Q) : P = Q := by
  classical
  have hn : 0 ≤ horizon n := by unfold horizon; positivity
  apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ hn (by simp)
  intro s _
  let z : Icc (0 : ℝ) (horizon n) := ⟨0, le_rfl, hn⟩
  let r := insert z s
  let k := r.card - 1
  have hr : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  have hk : r.card = k + 1 := by dsimp [k]; omega
  let e : Fin (k + 1) ≃o r := r.orderIsoOfFin hk
  let v : Fin (k + 1) → Icc (0 : ℝ) (horizon n) := fun i => (e i).val
  have hv : Monotone v := e.monotone
  have hv0 : v 0 = z := by
    let iz : r := ⟨z, Finset.mem_insert_self _ _⟩
    have hmin := hv (Fin.zero_le (e.symm iz))
    have he : v (e.symm iz) = z := congrArg Subtype.val (e.apply_symm_apply iz)
    rw [he] at hmin
    exact le_antisymm hmin (v 0).2.1
  let inc (p : D (horizon n) ℝ) (i : Fin k) := p (v i.succ) - p (v i.castSucc)
  let ev (p : D (horizon n) ℝ) (q : s) := p q
  let idx (q : s) : Fin (k + 1) := e.symm ⟨q, Finset.mem_insert_of_mem q.2⟩
  let recon (x : Fin k → ℝ) (q : s) :=
    ∑ j : Fin (idx q).val, x ⟨j.val, by have := (idx q).isLt; omega⟩
  have hinc (i : Fin k) : Measurable (fun p => inc p i) :=
    (BGW.Skorokhod.measurable_eval _).sub (BGW.Skorokhod.measurable_eval _)
  have hrec : Measurable recon := Measurable.of_eval fun _ => by
    dsimp only [recon]
    fun_prop
  have hmap (R : ProbabilityMeasure (D (horizon n) ℝ)) (hR : WithinHorizonLaw ν n R) :
      (R : Measure (D (horizon n) ℝ)).map ev =
        (Measure.pi fun i : Fin k =>
          (ν (horizonTime (v i.succ) - horizonTime (v i.castSucc)) : Measure ℝ)).map recon := by
    have hstart : ∀ᵐ p ∂(R : Measure (D (horizon n) ℝ)), p z = 0 := by
      have hm : Measurable (fun p : D (horizon n) ℝ => p z) :=
        BGW.Skorokhod.measurable_eval _
      have hs : MeasurableSet {x : ℝ | x = 0} := measurableSet_singleton _
      have hz : (R : Measure (D (horizon n) ℝ)).map (fun p => p z) =
          Measure.dirac 0 := hR.1
      rw [← ae_map_iff hm.aemeasurable hs, hz, ae_dirac_iff hs]
    have hae : ev =ᵐ[(R : Measure (D (horizon n) ℝ))] recon ∘ inc := by
      filter_upwards [hstart] with p hp
      funext q
      let g (j : ℕ) := p (v ⟨min j k, by omega⟩)
      have hg (j : ℕ) (hj : j ≤ k) : g j = p (v ⟨j, by omega⟩) := by
        exact congrArg (fun i => p (v i)) (Fin.ext (min_eq_left hj))
      have hi : (idx q).val ≤ k := Nat.le_of_lt_succ (idx q).isLt
      have hend : v (idx q) = q.val := congrArg Subtype.val (e.apply_symm_apply _)
      have hsum : recon (inc p) q = ∑ j ∈ Finset.range (idx q).val, (g (j + 1) - g j) := by
        rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro j _
        rw [hg (j.val + 1) (by omega), hg j.val (by omega)]
        rfl
      change p q = recon (inc p) q
      have hg0 : g 0 = p (v 0) := hg 0 (Nat.zero_le k)
      rw [hsum, Finset.sum_range_sub, hg _ hi, hg0, hend, hv0, hp, sub_zero]
    rw [Measure.map_congr hae, ← Measure.map_map hrec (Measurable.of_eval hinc),
      (hR.2.1 k v hv).map_fun_eq_pi_map (fun i => (hinc i).aemeasurable)]
    congr 1
    apply congrArg (fun m : Fin k → Measure ℝ => Measure.pi m)
    funext i
    exact hR.2.2 _ _ (hv (Fin.castSucc_le_succ i))
  apply ProbabilityMeasure.toMeasure_injective
  simpa only [ProbabilityMeasure.toMeasure_map] using (hmap P hP).trans (hmap Q hQ).symm

private theorem compatibleHorizonLaws (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hex : ∀ n, ∃ P, WithinHorizonLaw ν n P) :
    ∃ P : ∀ n, ProbabilityMeasure (D (horizon n) ℝ),
      (∀ n, WithinHorizonLaw ν n (P n)) ∧
      ∀ n,
        (P (n + 1)).map (restrict (strictMono_succHorizon.monotone (Nat.le_succ n))) = P n := by
  choose P hP using hex
  refine ⟨P, hP, fun n => withinHorizonLaw_unique ν n ?_ (hP n)⟩
  let hle : horizon n ≤ horizon (n + 1) := strictMono_succHorizon.monotone (Nat.le_succ n)
  let lift (t : Icc (0 : ℝ) (horizon n)) : Icc (0 : ℝ) (horizon (n + 1)) :=
    ⟨t, t.2.1, t.2.2.trans hle⟩
  let R := (P (n + 1)).map (restrict hle)
  change WithinHorizonLaw ν n R
  have hmap {E : Type} [MeasurableSpace E] (f : D (horizon n) ℝ → E)
      (hf : Measurable f) :
      (R : Measure (D (horizon n) ℝ)).map f =
        (P (n + 1) : Measure (D (horizon (n + 1)) ℝ)).map (f ∘ restrict hle) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hf (measurable_restrict hle)]
  refine ⟨(hmap _ (BGW.Skorokhod.measurable_eval _)).trans (hP (n + 1)).1, ?_, ?_⟩
  · intro k t ht
    let inc (i : Fin k) (p : D (horizon n) ℝ) := p (t i.succ) - p (t i.castSucc)
    have hm (i : Fin k) : Measurable (inc i) :=
      (BGW.Skorokhod.measurable_eval _).sub (BGW.Skorokhod.measurable_eval _)
    have himg (i : Fin k) : Measurable ((inc i) ∘ restrict hle) :=
      (hm i).comp (measurable_restrict hle)
    have hind := (hP (n + 1)).2.1 k (lift ∘ t) (show Monotone (lift ∘ t) from ht)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hm i).aemeasurable)).mpr
    refine (hmap _ (Measurable.of_eval hm)).trans
      ((hind.map_fun_eq_pi_map fun i => (himg i).aemeasurable).trans ?_)
    congr 1
    funext i
    exact (hmap _ (hm i)).symm
  · intro s t hst
    exact (hmap _
      ((BGW.Skorokhod.measurable_eval t).sub (BGW.Skorokhod.measurable_eval s))).trans
      ((hP (n + 1)).2.2 (lift s) (lift t) hst)

/-- Every continuous real convolution semigroup has a zero-start law on local càdlàg paths with
independent increments and stationary increment law `ν (t - s)` for every `s ≤ t`. -/
theorem exists_cadlag_convolution_law
    (ν : ℝ≥0 → ProbabilityMeasure ℝ)
    (hzero : (ν 0 : Measure ℝ) = Measure.dirac 0)
    (hadd : ∀ s t, (ν (s + t) : Measure ℝ) =
      ((ν s : Measure ℝ).prod (ν t : Measure ℝ)).map (fun p => p.1 + p.2))
    (hcont : Continuous ν) :
    ∃ μ : ProbabilityMeasure DLoc,
      (μ : Measure DLoc).map (DLoc.eval 0) = Measure.dirac 0 ∧
      HasIndepIncrements (fun t (p : DLoc) => p.1 t) (μ : Measure DLoc) ∧
      ∀ s t, s ≤ t →
        (μ : Measure DLoc).map (fun p => p.1 t - p.1 s) = (ν (t - s) : Measure ℝ) := by
  apply glueHorizonLaws ν
  apply compatibleHorizonLaws ν
  exact exists_compact_cadlag_convolution_law ν hzero hadd hcont

end BGW.Probability.Levy
