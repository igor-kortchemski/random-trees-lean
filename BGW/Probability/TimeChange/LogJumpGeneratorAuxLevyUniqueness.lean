/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.TimeChange.LogJumpGeneratorAuxLevy

import BGW.Skorokhod.MeasurableLaws

/-!
# Uniqueness of an [BertoinKortchemski2016] Lévy path law

Independent increments reconstruct all finite-dimensional evaluation laws. Skorokhod's
finite-dimensional extension theorem and projective restriction then determine the local law.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.TimeChange

open BGW.Skorokhod BGW.Probability.Feller

namespace LogJumpApproximation

private def nonnegativeTimeOfIcc {T : ℝ≥0} (t : Set.Icc (0 : ℝ) (T : ℝ)) : ℝ≥0 :=
  ⟨t, t.property.1⟩

private theorem sum_range_sub_seq (g : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (g (j + 1) - g j)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private def cumulative {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin i.val, x ⟨j.val, by omega⟩

private theorem eval_eq_initial_add_cumulative {T : ℝ} {n : ℕ}
    (v : Fin (n + 1) → Set.Icc (0 : ℝ) T) (f : D T ℝ) (i : Fin (n + 1)) :
    f (v i) = f (v 0) + cumulative (fun j => f (v j.succ) - f (v j.castSucc)) i := by
  have hin : i.val ≤ n := by omega
  let g : ℕ → ℝ := fun j => f (v ⟨min j n, by omega⟩)
  let d : Fin n → ℝ := fun j => f (v j.succ) - f (v j.castSucc)
  have hsum :
      (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) = cumulative d i := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [cumulative, d]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j.val < n := by omega
    have hj1n : j.val + 1 ≤ n := by omega
    simp only [g, min_eq_left hjn.le, min_eq_left hj1n]
  have htel := sum_range_sub_seq g i.val
  have hg_i : g i.val = f (v i) := by
    change f (v ⟨min i.val n, by omega⟩) = f (v i)
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left hin)
  have hg_0 : g 0 = f (v 0) := by
    change f (v ⟨min 0 n, by omega⟩) = f (v 0)
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left (Nat.zero_le n))
  rw [hsum] at htel
  rw [hg_i, hg_0] at htel
  linarith

private theorem ae_start_of_levy_spec {data : LogJumpGeneratorData} {x : ℝ}
    {μ : ProbabilityMeasure DLoc} (hμ : IsLevyLocalLaw data x μ) :
    ∀ᵐ p ∂(μ : Measure DLoc), p.1 0 = x := by
  have hm : ∀ᵐ y ∂((μ : Measure DLoc).map (DLoc.eval 0)), y = x := by
    rw [hμ.1]
    exact MeasureTheory.ae_dirac_iff (measurableSet_singleton x) |>.2 rfl
  exact (MeasureTheory.ae_map_iff (DLoc.measurable_eval 0).aemeasurable
    (p := fun y : ℝ => y = x) (measurableSet_singleton x)).1 hm

private theorem map_increments_restrict {data : LogJumpGeneratorData} {x : ℝ} {T : ℝ≥0}
    {μ : ProbabilityMeasure DLoc} (hμ : IsLevyLocalLaw data x μ)
    {n : ℕ} (v : Fin (n + 1) → Set.Icc (0 : ℝ) (T : ℝ)) (hv : StrictMono v) :
    let inc : D (T : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
    Measure.map inc ((μ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
      Measure.pi (fun i : Fin n => (μ : Measure DLoc).map
        (fun p => p.1 (nonnegativeTimeOfIcc (v i.succ)) - p.1 (nonnegativeTimeOfIcc (v i.castSucc)))) := by
  dsimp only
  let t : Fin (n + 1) → ℝ≥0 := fun i => nonnegativeTimeOfIcc (v i)
  let inc : D (T : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  let incLoc : DLoc → (Fin n → ℝ) := fun p i => p.1 (t i.succ) - p.1 (t i.castSucc)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hincLoc : ∀ i : Fin n, AEMeasurable
      (fun p : DLoc => p.1 (t i.succ) - p.1 (t i.castSucc)) (μ : Measure DLoc) :=
    fun i => by
      change AEMeasurable (DLoc.eval (t i.succ) - DLoc.eval (t i.castSucc))
        (μ : Measure DLoc)
      exact ((DLoc.measurable_eval (t i.succ)).sub
        (DLoc.measurable_eval (t i.castSucc))).aemeasurable
  have ht : Monotone t := by
    intro i j hij
    exact hv.monotone hij
  have hcomp : inc ∘ DLoc.restrict T = incLoc := by
    funext p
    rfl
  change Measure.map inc ((μ : Measure DLoc).map (DLoc.restrict T)) = _
  rw [Measure.map_map hinc (DLoc.measurable_restrict T), hcomp]
  exact (hμ.2.1 n t ht).map_fun_eq_pi_map hincLoc

private theorem map_eval_finset_eq {data : LogJumpGeneratorData} {x : ℝ} {T : ℝ≥0}
    {μ ν : ProbabilityMeasure DLoc} (hμ : IsLevyLocalLaw data x μ)
    (hν : IsLevyLocalLaw data x ν) (s : Finset (Set.Icc (0 : ℝ) (T : ℝ))) :
    Measure.map (fun f : D (T : ℝ) ℝ => fun q : s => f q)
        ((μ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
      Measure.map (fun f : D (T : ℝ) ℝ => fun q : s => f q)
        ((ν.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) := by
  classical
  let z : Set.Icc (0 : ℝ) (T : ℝ) := ⟨0, le_rfl, T.coe_nonneg⟩
  let r := insert z s
  have hrpos : 0 < r.card := Finset.card_pos.mpr ⟨z, Finset.mem_insert_self _ _⟩
  let n := r.card - 1
  have hn : n + 1 = r.card := by dsimp [n]; omega
  let e : Fin (n + 1) ≃o r := (Fin.castOrderIso hn).trans (r.orderIsoOfFin rfl)
  let v : Fin (n + 1) → Set.Icc (0 : ℝ) (T : ℝ) := fun i => (e i).val
  let zr : r := ⟨z, Finset.mem_insert_self _ _⟩
  have hmin : e 0 ≤ zr := by
    have hle := e.monotone (Fin.zero_le (e.symm zr))
    simpa using hle
  have hv0 : v 0 = z := by
    apply Subtype.ext
    apply le_antisymm
    · change ((e 0).val : ℝ) ≤ (z : ℝ)
      exact_mod_cast hmin
    · exact (e 0).val.property.1
  have hv : StrictMono v := by
    intro i j hij
    change e i < e j
    exact e.strictMono hij
  have hv0' : (v 0 : ℝ) = 0 := by simpa [z] using congrArg Subtype.val hv0
  let inc : D (T : ℝ) ℝ → (Fin n → ℝ) := fun f i => f (v i.succ) - f (v i.castSucc)
  let stepLaw : Fin n → Measure ℝ := fun i => (μ : Measure DLoc).map
    (fun p => p.1 (nonnegativeTimeOfIcc (v i.succ)) - p.1 (nonnegativeTimeOfIcc (v i.castSucc)))
  let evalR : D (T : ℝ) ℝ → (r → ℝ) := fun f q => f q.val
  let recon : (Fin n → ℝ) → (r → ℝ) := fun y q =>
    x + cumulative y (e.symm q)
  have hinc : Measurable inc := Measurable.of_eval fun i =>
    (measurable_eval (v i.succ)).sub (measurable_eval (v i.castSucc))
  have hev : Measurable evalR := Measurable.of_eval fun q => measurable_eval q.val
  have hrec : Measurable recon := Measurable.of_eval fun q => by
    dsimp [recon, cumulative]
    fun_prop
  have hstepν : ∀ i : Fin n, (ν : Measure DLoc).map
      (fun p => p.1 (nonnegativeTimeOfIcc (v i.succ)) - p.1 (nonnegativeTimeOfIcc (v i.castSucc))) = stepLaw i := by
    intro i
    apply Measure.ext_of_charFun
    funext u
    have hle : nonnegativeTimeOfIcc (v i.castSucc) ≤ nonnegativeTimeOfIcc (v i.succ) := by
      exact_mod_cast hv.monotone (Fin.castSucc_le_succ i)
    rw [hν.2.2 _ _ hle u, hμ.2.2 _ _ hle u]
  have hsourceμ : Measure.map inc
      ((μ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
        Measure.pi stepLaw := map_increments_restrict hμ v hv
  have hsourceν : Measure.map inc
      ((ν.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
        Measure.pi stepLaw := by
    rw [map_increments_restrict hν v hv]
    exact congrArg Measure.pi (funext hstepν)
  have hstartμ : ∀ᵐ f ∂((μ.map (DLoc.restrict T) : ProbabilityMeasure _) :
      Measure (D (T : ℝ) ℝ)), f z = x := by
    apply (MeasureTheory.ae_map_iff (DLoc.measurable_restrict T).aemeasurable
      (p := fun f : D (T : ℝ) ℝ => f z = x)
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    change ∀ᵐ p ∂(μ : Measure DLoc), p.1 0 = x
    exact ae_start_of_levy_spec hμ
  have hstartν : ∀ᵐ f ∂((ν.map (DLoc.restrict T) : ProbabilityMeasure _) :
      Measure (D (T : ℝ) ℝ)), f z = x := by
    apply (MeasureTheory.ae_map_iff (DLoc.measurable_restrict T).aemeasurable
      (p := fun f : D (T : ℝ) ℝ => f z = x)
      (measurableSet_eq_fun (measurable_eval z) measurable_const)).2
    change ∀ᵐ p ∂(ν : Measure DLoc), p.1 0 = x
    exact ae_start_of_levy_spec hν
  have hEval (ξ : ProbabilityMeasure DLoc)
      (hstart : ∀ᵐ f ∂((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) :
        Measure (D (T : ℝ) ℝ)), f z = x)
      (hsource : Measure.map inc
        ((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) = Measure.pi stepLaw) :
      Measure.map evalR ((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
        Measure.map recon (Measure.pi stepLaw) := by
    have hae : evalR =ᵐ[((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) :
        Measure (D (T : ℝ) ℝ))] recon ∘ inc := by
      filter_upwards [hstart] with f hf
      funext q
      have htime : v (e.symm q) = q.val := by
        change (e (e.symm q)).val = q.val
        rw [e.apply_symm_apply]
      have heval := eval_eq_initial_add_cumulative v f (e.symm q)
      have hzero : f (v 0) = x := by rw [hv0]; exact hf
      rw [htime, hzero] at heval
      exact heval
    calc
      Measure.map evalR ((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
          Measure.map (recon ∘ inc) _ := Measure.map_congr hae
      _ = Measure.map recon (Measure.map inc
          ((ξ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _)) :=
        (Measure.map_map hrec hinc).symm
      _ = Measure.map recon (Measure.pi stepLaw) := by rw [hsource]
  have hEvalμν := (hEval μ hstartμ hsourceμ).trans (hEval ν hstartν hsourceν).symm
  let proj : (r → ℝ) → (s → ℝ) := fun g q =>
    g ⟨q.val, Finset.mem_insert_of_mem q.property⟩
  let evalS : D (T : ℝ) ℝ → (s → ℝ) := fun f q => f q.val
  have hproj : Measurable proj := Measurable.of_eval fun q =>
    measurable_pi_apply
      (⟨q.val, Finset.mem_insert_of_mem q.property⟩ : r)
  change Measure.map evalS ((μ.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _) =
    Measure.map evalS ((ν.map (DLoc.restrict T) : ProbabilityMeasure _) : Measure _)
  rw [show evalS = proj ∘ evalR by funext f q; rfl,
    ← Measure.map_map hproj hev, ← Measure.map_map hproj hev, hEvalμν]

/-- The start, independent increments and increment characteristic functions determine a local
càdlàg path law. -/
theorem levyLocalLaw_unique_of_spec {data : LogJumpGeneratorData} {x : ℝ}
    (μ ν : ProbabilityMeasure DLoc) (hμ : IsLevyLocalLaw data x μ)
    (hν : IsLevyLocalLaw data x ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply DLoc.measure_ext_of_restrict
  intro n
  let P : ProbabilityMeasure (D (n : ℝ≥0) ℝ) := μ.map (DLoc.restrict (n : ℝ≥0))
  let Q : ProbabilityMeasure (D (n : ℝ≥0) ℝ) := ν.map (DLoc.restrict (n : ℝ≥0))
  have hPQ : P = Q := by
    apply BGW.Skorokhod.ext_of_finiteDimensional (S := Set.univ) dense_univ
      (n : ℝ≥0).coe_nonneg (by simp)
    intro s hs
    apply ProbabilityMeasure.toMeasure_injective
    exact map_eval_finset_eq hμ hν s
  exact congrArg ProbabilityMeasure.toMeasure hPQ

end LogJumpApproximation

end BGW.Probability.TimeChange
