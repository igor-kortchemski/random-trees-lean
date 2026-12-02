/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssembly
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Arrival-gap law of a unit Poisson clock

Sorted finite cylinders identify two unit Poisson counting processes. Since arrival gaps
reconstruct the count, and conversely recover the gaps of the exponential construction, this
identifies the law of the rational-arrival gaps with the independent exponential product law.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.TimeChange

open Lamperti

private def gapCumulative {n : ℕ} (x : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ j : Fin i.val, x ⟨j.val, by omega⟩

private theorem gap_eval_eq_cumulative {n : ℕ} (v : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (i : Fin (n + 1)) :
    f (v i) = f (v 0) + gapCumulative
      (fun j => f (v j.succ) - f (v j.castSucc)) i := by
  have hin : i.val ≤ n := by omega
  let g : ℕ → ℝ := fun j => f (v ⟨min j n, by omega⟩)
  have hsum :
      (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) = gapCumulative
        (fun j => f (v j.succ) - f (v j.castSucc)) i := by
    rw [← Fin.sum_univ_eq_sum_range]
    dsimp [gapCumulative, g]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [min_eq_left (by omega : j.val ≤ n), min_eq_left (by omega : j.val + 1 ≤ n)]
  have htel : (∑ j ∈ Finset.range i.val, (g (j + 1) - g j)) = g i.val - g 0 := by
    induction i.val with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [hsum] at htel
  have hgi : g i.val = f (v i) := by
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left hin)
  have hg0 : g 0 = f (v 0) := by
    apply congrArg (fun j : Fin (n + 1) => f (v j))
    exact Fin.ext (min_eq_left (Nat.zero_le n))
  rw [hgi, hg0] at htel
  linarith

private def gapEval {Ω : Type*} (N : Ω → ℝ → ℝ) (s : Finset ℝ) : Ω → (s → ℝ) :=
  fun ω q => N ω q.val

private def gapIncrements {Ω : Type*} (N : Ω → ℝ → ℝ) {n : ℕ}
    (v : Fin (n + 1) → ℝ) : Ω → (Fin n → ℝ) :=
  fun ω i => N ω (v i.succ) - N ω (v i.castSucc)

private def gapRecon {r : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o r)
    (y : Fin n → ℝ) (q : r) : ℝ :=
  gapCumulative y (e.symm q)

private theorem measurable_gapRecon {r : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o r) :
    Measurable (gapRecon e) := by
  apply Measurable.of_eval
  intro q
  dsimp [gapRecon, gapCumulative]
  fun_prop

private theorem map_unitPoissonClock_increment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N)
    {s t : ℝ} (hst : s ≤ t) :
    μ.map (fun ω => N ω t - N ω s) =
      Po(ℝ, (max 0 t - max 0 s).toNNReal) := by
  have hclip (u : ℝ) : (fun ω => N ω u) = (fun ω => N ω (max 0 u)) := by
    funext ω
    by_cases hu : 0 ≤ u
    · rw [max_eq_right hu]
    · have hu' : u ≤ 0 := le_of_not_ge hu
      rw [max_eq_left hu', hN.2.2.2.1 ω u hu', hN.2.2.2.1 ω 0 le_rfl]
  have hfun : (fun ω => N ω t - N ω s) =
      (fun ω => N ω (max 0 t) - N ω (max 0 s)) := by
    funext ω
    rw [congrFun (hclip t) ω, congrFun (hclip s) ω]
  rw [hfun]
  exact hN.2.2.2.2.2.2 (le_max_left 0 s) (max_le_max le_rfl hst)

private theorem map_unitPoissonClock_increments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N)
    {n : ℕ} (v : Fin (n + 1) → ℝ) (hv : Monotone v) :
    μ.map (gapIncrements N v) = Measure.pi (fun i : Fin n =>
      Po(ℝ, (max 0 (v i.succ) - max 0 (v i.castSucc)).toNNReal)) := by
  have hm (i : Fin n) : AEMeasurable
      (fun ω => N ω (v i.succ) - N ω (v i.castSucc)) μ :=
    ((hN.1.comp (measurable_id.prodMk measurable_const)).sub
      (hN.1.comp (measurable_id.prodMk measurable_const))).aemeasurable
  change μ.map (fun ω (i : Fin n) => N ω (v i.succ) - N ω (v i.castSucc)) = _
  rw [(hN.2.2.2.2.2.1 n v hv).map_fun_eq_pi_map hm]
  congr 1
  funext i
  exact map_unitPoissonClock_increment hN (hv (Fin.castSucc_le_succ i))

private theorem gap_map_eval_of_increments
    {Ξ : Type*} [MeasurableSpace Ξ] {ξ : Measure Ξ} {Y : Ξ → ℝ → ℝ}
    {r : Finset ℝ} {n : ℕ} (e : Fin (n + 1) ≃o r) (v : Fin (n + 1) → ℝ)
    (hv0 : v 0 = 0) (hve : v = fun i => (e i).val)
    (stepLaw : Fin n → Measure ℝ)
    (hY : IsUnitPoissonClock ξ Y)
    (hsource : ξ.map (gapIncrements Y v) = Measure.pi stepLaw) :
    ξ.map (gapEval Y r) = (Measure.pi stepLaw).map (gapRecon e) := by
    have hae : gapEval Y r =ᵐ[ξ] (gapRecon e) ∘ gapIncrements Y v := by
      filter_upwards [] with ω
      funext q
      have htime : v (e.symm q) = q.val := by
        rw [hve]
        change (e (e.symm q)).val = q.val
        rw [e.apply_symm_apply]
      have heval := gap_eval_eq_cumulative v (Y ω) (e.symm q)
      have hzero : Y ω (v 0) = 0 := by
        rw [hv0, hY.2.2.2.1 ω 0 le_rfl]
      rw [htime, hzero, zero_add] at heval
      exact heval
    calc
      ξ.map (gapEval Y r) = ξ.map ((gapRecon e) ∘ gapIncrements Y v) :=
        Measure.map_congr hae
      _ = (ξ.map (gapIncrements Y v)).map (gapRecon e) :=
        (Measure.map_map (measurable_gapRecon e)
          (Measurable.of_eval fun i =>
            ((hY.1.comp (measurable_id.prodMk measurable_const)).sub
              (hY.1.comp (measurable_id.prodMk measurable_const))))).symm
      _ = (Measure.pi stepLaw).map (gapRecon e) := by rw [hsource]

private theorem map_unitPoissonClock_finset_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {N : Ω → ℝ → ℝ} {N' : Ω' → ℝ → ℝ}
    (hN : IsUnitPoissonClock μ N) (hN' : IsUnitPoissonClock ν N') (s : Finset ℝ) :
    μ.map (gapEval N s) = ν.map (gapEval N' s) := by
  classical
  let r := insert 0 (s.filter (0 ≤ ·))
  have hrnonneg (q : r) : 0 ≤ q.val := by
    have hq := q.property
    simp only [r, Finset.mem_insert, Finset.mem_filter] at hq
    rcases hq with hq | hq
    · simp [hq]
    · exact hq.2
  have hrpos : 0 < r.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let n := r.card - 1
  have hn : n + 1 = r.card := by dsimp [n]; omega
  let e : Fin (n + 1) ≃o r := (Fin.castOrderIso hn).trans (r.orderIsoOfFin rfl)
  let v : Fin (n + 1) → ℝ := fun i => (e i).val
  let zr : r := ⟨0, Finset.mem_insert_self _ _⟩
  have hmin : e 0 ≤ zr := by
    have hle := e.monotone (Fin.zero_le (e.symm zr))
    simpa using hle
  have hv0 : v 0 = 0 := by
    apply le_antisymm
    · exact_mod_cast hmin
    · exact hrnonneg (e 0)
  have hv : Monotone v := fun _ _ hij => e.monotone hij
  let stepLaw : Fin n → Measure ℝ := fun i =>
    Po(ℝ, (max 0 (v i.succ) - max 0 (v i.castSucc)).toNNReal)
  have hEvalN : μ.map (gapEval N r) = (Measure.pi stepLaw).map (gapRecon e) :=
    gap_map_eval_of_increments e v hv0 rfl stepLaw hN
      (map_unitPoissonClock_increments hN v hv)
  have hEvalN' : ν.map (gapEval N' r) = (Measure.pi stepLaw).map (gapRecon e) := by
    have hs := map_unitPoissonClock_increments hN' v hv
    exact gap_map_eval_of_increments e v hv0 rfl stepLaw hN' hs
  let proj : (r → ℝ) → (s → ℝ) := fun f q =>
    if hq : 0 ≤ q.val then f ⟨q.val, by simp [r, q.property, hq]⟩ else 0
  have hproj : Measurable proj := by
    apply Measurable.of_eval
    intro q
    by_cases hq : 0 ≤ q.val
    · simp only [proj, dite_eq_left hq]
      exact measurable_pi_apply _
    · simp only [proj, dite_eq_right hq]
      exact measurable_const
  -- The pointwise zero branch below is proved directly to avoid abstracting over the clock law.
  rw [show gapEval N s = proj ∘ gapEval N r by
    funext ω q
    by_cases hq : 0 ≤ q.val
    · simp [gapEval, proj, hq]
    · simp only [gapEval, proj, Function.comp_apply, dite_eq_right hq]
      exact hN.2.2.2.1 ω q.val (le_of_not_ge hq)]
  rw [show gapEval N' s = proj ∘ gapEval N' r by
    funext ω q
    by_cases hq : 0 ≤ q.val
    · simp [gapEval, proj, hq]
    · simp only [gapEval, proj, Function.comp_apply, dite_eq_right hq]
      exact hN'.2.2.2.1 ω q.val (le_of_not_ge hq)]
  have hmN : Measurable (gapEval N r) := Measurable.of_eval fun q =>
    hN.1.comp (measurable_id.prodMk measurable_const)
  have hmN' : Measurable (gapEval N' r) := Measurable.of_eval fun q =>
    hN'.1.comp (measurable_id.prodMk measurable_const)
  rw [← Measure.map_map hproj hmN, ← Measure.map_map hproj hmN', hEvalN, hEvalN']

private theorem map_unitPoissonClock_process_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {N : Ω → ℝ → ℝ} {N' : Ω' → ℝ → ℝ}
    (hN : IsUnitPoissonClock μ N) (hN' : IsUnitPoissonClock ν N') :
    μ.map (fun ω t => N ω t) = ν.map (fun ω t => N' ω t) := by
  let _ := isProbabilityMeasure_of_isUnitPoissonClock hN
  let _ := isProbabilityMeasure_of_isUnitPoissonClock hN'
  have hm : AEMeasurable (fun ω t => N ω t) μ :=
    (Measurable.of_eval fun t => hN.1.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hm' : AEMeasurable (fun ω t => N' ω t) ν :=
    (Measurable.of_eval fun t => hN'.1.comp (measurable_id.prodMk measurable_const)).aemeasurable
  have hlim := isProjectiveLimit_map hm
  have hlim' := isProjectiveLimit_map hm'
  rw [show (fun I : Finset ℝ => ν.map (fun ω => I.restrict (fun t => N' ω t))) =
      (fun I : Finset ℝ => μ.map (fun ω => I.restrict (fun t => N ω t))) by
    funext I
    exact (map_unitPoissonClock_finset_eq hN hN' I).symm] at hlim'
  exact hlim.unique hlim'

private theorem gap_partialSum_nonneg {z : ℕ → ℝ} (hz : z ∈ goodGaps) (k : ℕ) :
    0 ≤ RealWalk.partialSum z k := by
  apply Finset.sum_nonneg
  intro i hi
  exact (hz.1 i).le

private theorem clockGaps_expCount_of_good {z : ℕ → ℝ} (hz : z ∈ goodGaps) :
    clockGaps (fun t => (expCount z t : ℝ)) = z := by
  have hstrict : StrictMono (RealWalk.partialSum z) :=
    strictMono_partialSum_of_pos hz.1
  have hlevel (k : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      (k : ℝ) ≤ (expCount z t : ℝ) ↔ RealWalk.partialSum z k ≤ t := by
    rw [Nat.cast_le, expCount, regularGaps, ite_eq_left hz]
    constructor
    · intro hk
      obtain ⟨h0 | hA, hlt⟩ := (arrivalIndex_eq_iff hstrict hz.2 t
        (arrivalIndex (RealWalk.partialSum z) t)).mp rfl
      · have hk0 : k = 0 := by omega
        simp [hk0, RealWalk.partialSum, ht]
      · exact (hstrict.monotone hk).trans hA
    · intro hk
      by_contra hlt
      have hidx : arrivalIndex (RealWalk.partialSum z) t < k := by omega
      obtain ⟨_, hnext⟩ := (arrivalIndex_eq_iff hstrict hz.2 t
        (arrivalIndex (RealWalk.partialSum z) t)).mp rfl
      exact (not_lt_of_ge hk) (hnext.trans_le
        (hstrict.monotone (Nat.succ_le_of_lt hidx)))
  funext k
  unfold clockGaps
  rw [rationalArrival_eq _ (gap_partialSum_nonneg hz (k + 1)) (hlevel (k + 1)),
    rationalArrival_eq _ (gap_partialSum_nonneg hz k) (hlevel k)]
  simp [RealWalk.partialSum, Finset.sum_range_succ]

private theorem map_clockGaps {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N : Ω → ℝ → ℝ} (hN : IsUnitPoissonClock μ N) :
    μ.map (clockGaps ∘ N) = Measure.infinitePi (fun _ : ℕ => expMeasure 1) := by
  let E : (ℕ → ℝ) → (ℝ → ℝ) := fun z t => (expCount z t : ℝ)
  let C : (ℝ → ℝ) → (ℕ → ℝ) := clockGaps
  have hmE : Measurable E := Measurable.of_eval fun t =>
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      (measurable_expCount.comp (measurable_id.prodMk measurable_const))
  have hmC : Measurable C :=
    measurable_clockGaps (N := id) (fun t => measurable_pi_apply t)
  have hmG : Measurable (clockGaps ∘ N) := measurable_clockGaps fun t =>
    hN.1.comp (measurable_id.prodMk measurable_const)
  have hrec : ∀ᵐ ω ∂μ, C (E (clockGaps (N ω))) = clockGaps (N ω) := by
    filter_upwards [ae_clockGaps_recover hN] with ω hω
    dsimp [C, E]
    rw [show (fun t => (expCount (clockGaps (N ω)) t : ℝ)) = N ω from funext hω]
  have hrecExp : ∀ᵐ z ∂iidExp, C (E z) = z := by
    filter_upwards [ae_goodGaps] with z hz
    exact clockGaps_expCount_of_good hz
  have hcount : μ.map (E ∘ (clockGaps ∘ N)) = iidExp.map E := by
    calc
      μ.map (E ∘ (clockGaps ∘ N)) = μ.map (fun ω t => N ω t) := by
        apply Measure.map_congr
        filter_upwards [ae_clockGaps_recover hN] with ω hω
        exact funext hω
      _ = iidExp.map E := map_unitPoissonClock_process_eq hN isUnitPoissonClock_expCount
  change μ.map (clockGaps ∘ N) = iidExp
  calc
    μ.map (clockGaps ∘ N) = μ.map ((C ∘ E) ∘ (clockGaps ∘ N)) := by
      apply Measure.map_congr
      filter_upwards [hrec] with ω hω
      exact hω.symm
    _ = (μ.map (E ∘ (clockGaps ∘ N))).map C :=
      (Measure.map_map hmC (hmE.comp hmG)).symm
    _ = (iidExp.map E).map C := by rw [hcount]
    _ = iidExp.map (C ∘ E) := Measure.map_map hmC hmE
    _ = iidExp := (Measure.map_congr hrecExp).trans Measure.map_id

end BGW.Probability.TimeChange
