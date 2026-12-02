/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxHolding
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxArrivals
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# The common lattice sampler

The raw log path and the two physical-time paths use the same stopped trajectory and arrival
gaps. The real logarithm uses a positive representative of the zero state.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability BGW.Skorokhod
open scoped ENNReal NNReal Topology

namespace BGW.Probability.TimeChange.Lamperti

private abbrev Carrier := (ℕ → ℕ) × (ℕ → ℝ)

private theorem map_comp_of_preserving {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {μ : Measure Ω} {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {g : Ω' → E} (hg : Measurable g) :
    μ.map (g ∘ f) = ν.map g := by
  rw [← Measure.map_map hg hf.measurable, hf.map_eq]

private theorem iIndepFun_comp_of_preserving {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Ω'}
    {f : Ω → Ω'} (hf : MeasurePreserving f μ ν) {g : ι → Ω' → ℝ}
    (hg : ∀ i, Measurable (g i)) (hi : iIndepFun g ν) :
    iIndepFun (fun i => g i ∘ f) μ := by
  apply (iIndepFun_iff_map_fun_eq_pi_map fun i => ((hg i).comp hf.measurable).aemeasurable).mpr
  simp_rw [map_comp_of_preserving hf (hg _)]
  exact (map_comp_of_preserving hf (Measurable.of_eval hg)).trans
    (hi.map_fun_eq_pi_map fun i => (hg i).aemeasurable)

private noncomputable abbrev stoppedState (M k : ℕ) (x : ℕ → ℕ) : ℕ :=
  stoppedProcess (fun i (w : ℕ → ℕ) => w i)
    (hittingAfter (fun i (w : ℕ → ℕ) => w i) (Iic M) 0) k x

private theorem measurable_stoppedState (M : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] {x : Ω → ℕ → ℕ} {k : Ω → ℕ}
    (hx : Measurable x) (hk : Measurable k) :
    Measurable (fun ω => stoppedState M (k ω) (x ω)) := by
  let ℱ := Filtration.const ℕ (inferInstance : MeasurableSpace (ℕ → ℕ)) le_rfl
  have had : StronglyAdapted ℱ (fun j (w : ℕ → ℕ) => w j) :=
    fun j => (measurable_pi_apply j).stronglyMeasurable
  have hhit := had.adapted.isStoppingTime_hittingAfter (n := 0) (s := Iic M)
    MeasurableSet.of_discrete
  have hm (j : ℕ) : Measurable (fun ω => stoppedState M j (x ω)) :=
    (had.stronglyMeasurable_stoppedProcess_of_discrete hhit j).measurable.comp hx
  intro s hs
  have he : (fun ω => stoppedState M (k ω) (x ω)) ⁻¹' s =
      ⋃ j : ℕ, k ⁻¹' {j} ∩ (fun ω => stoppedState M j (x ω)) ⁻¹' s := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun h => ⟨k ω, rfl, h⟩, by rintro ⟨j, rfl, h⟩; exact h⟩
  rw [he]
  exact MeasurableSet.iUnion fun j =>
    (hk (measurableSet_singleton j)).inter (hm j hs)

private noncomputable def logState (M n j : ℕ) : ℝ :=
  Real.log ((if M = 0 ∧ j = 0 then 1 / 2 else max 1 (j : ℝ)) / max 1 (n : ℝ))

private theorem exp_logState (M : ℕ) {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) * Real.exp (logState M n j) =
      if M = 0 ∧ j = 0 then 1 / 2 else max 1 (j : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold logState
  rw [max_eq_right hn', Real.exp_log]
  · exact mul_div_cancel₀ _ (zero_lt_one.trans_le hn').ne'
  · apply div_pos _ (zero_lt_one.trans_le hn')
    split_ifs
    · norm_num
    · exact zero_lt_one.trans_le (le_max_left _ _)

private theorem rawRateAtIndex_eq {a : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n) (M k : ℕ)
    (x : ℕ → ℕ) :
    let j := ⌊(n : ℝ) * Real.exp (logState M n (stoppedState M k x))⌋₊
    (if M < j then a j else 0) / a n = rawRateAtIndex a M n x k := by
  dsimp only
  rw [exp_logState M hn]
  let τ := hittingAfter (fun i (w : ℕ → ℕ) => w i) (Iic M) 0 x
  have hτ : ((k : ℝ≥0∞) < chainAbs M x) ↔ (k : WithTop ℕ) < τ :=
    ENat.natCast_lt_toENNReal
  by_cases hk : (k : WithTop ℕ) < τ
  · have hx : M < x k := lt_of_not_ge (notMem_of_lt_hittingAfter hk (Nat.zero_le _))
    have hs : stoppedState M k x = x k := by
      change x (min (k : WithTop ℕ) τ).untopA = _
      rw [min_eq_left hk.le]
      rfl
    have hx₀ : x k ≠ 0 := by omega
    have hx₁ : (1 : ℝ) ≤ x k := by exact_mod_cast (show 1 ≤ x k by omega)
    simp only [hs, hx₀, and_false, ite_false, max_eq_right hx₁, Nat.floor_natCast,
      ite_eq_left hx, rawRateAtIndex, ite_eq_left (hτ.mpr hk)]
  · have hle : τ ≤ (k : WithTop ℕ) := le_of_not_gt hk
    have hfin := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    have hs : stoppedState M k x ≤ M := by
      change x (min (k : WithTop ℕ) τ).untopA ≤ M
      rw [min_eq_right hle]
      exact hittingAfter_mem_set_of_ne_top hfin
    have hj : ⌊if M = 0 ∧ stoppedState M k x = 0 then (1 : ℝ) / 2
        else max 1 (stoppedState M k x : ℝ)⌋₊ ≤ M := by
      split_ifs with h
      · rw [show ⌊(1 : ℝ) / 2⌋₊ = 0 by norm_num]
        exact Nat.zero_le _
      · have hM : 1 ≤ M := by omega
        have hreal : max (1 : ℝ) (stoppedState M k x : ℝ) ≤ M :=
          max_le (by exact_mod_cast hM) (by exact_mod_cast hs)
        exact Nat.floor_le_of_le hreal
    simp only [ite_eq_right (not_lt_of_ge hj), zero_div, rawRateAtIndex,
      ite_eq_right (fun h => hk (hτ.mp h))]

private noncomputable def sampledLogPath {a : ℕ → ℝ}
    (ha : ∀ j, 1 ≤ j → 0 < a j) (M n : ℕ) (p : Carrier) (hp : p ∈ goodPair a) : DLoc :=
  ⟨fun t => logState M n (stoppedState M (arrivalIndex (rawTime a M p) t) p.1),
    isCadlag_arrivalIndex_comp NNReal.continuous_coe
      (fun _ _ h => h) (strictMono_partialSum_of_pos (rawGap_pos ha M p hp.1.1))
      (hp.2 M) (fun k => logState M n (stoppedState M k p.1))⟩

private theorem measurable_sampledLogPath {a : ℕ → ℝ}
    (ha : ∀ j, 1 ≤ j → 0 < a j) (M n : ℕ) :
    Measurable (fun p : Carrier => sampledLogPath ha M n (regularPair a n p)
      (regularPair_good ha n p)) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap _ (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) _) ≤ _
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp]
  intro t
  apply Measurable.comap_le
  change Measurable (fun p : Carrier => logState M n
    (stoppedState M (arrivalIndex (rawTime a M (regularPair a n p)) t) (regularPair a n p).1))
  apply (measurable_of_countable (logState M n)).comp
  refine measurable_stoppedState M (measurable_fst.comp (measurable_regularPair a n)) ?_
  apply measurable_arrivalIndex _ (u := fun _ => (t : ℝ)) (measurable_const)
    (fun p => strictMono_partialSum_of_pos (rawGap_pos ha M _
      (regularPair_good ha n p).1.1)) (fun p => (regularPair_good ha n p).2 M)
  intro k
  exact (Finset.measurable_fun_sum _ fun j _ =>
    (measurable_rawGap a M j).comp (measurable_regularPair a n))

private noncomputable def sampledPoissonPath (a : ℕ → ℝ) (M n : ℕ) (H : ℝ)
    (p : Carrier) : D H ℝ where
  toFun t := (stoppedState M (expCount p.2 (a n * t.1)) p.1 : ℝ) / n
  isCadlag' := by
    by_cases han : 0 < a n
    · let u (t : Icc (0 : ℝ) H) := a n * t.1
      have hu : Continuous u := continuous_const.mul continuous_subtype_val
      have hm : StrictMono u := fun s t h =>
        mul_lt_mul_of_pos_left (show s.1 < t.1 from h) han
      exact isCadlag_arrivalIndex_comp hu hm
        (strictMono_partialSum_of_pos (regularGaps_good p.2).1) (regularGaps_good p.2).2
        (fun k => (stoppedState M k p.1 : ℝ) / n)
    · have he (t : Icc (0 : ℝ) H) : expCount p.2 (a n * t.1) = 0 :=
        expCount_nonpos _ (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt han) t.2.1)
      simpa only [he] using
        (IsCadlag.const (c := (stoppedState M 0 p.1 : ℝ) / n) :
          IsCadlag (fun _ : Icc (0 : ℝ) H => (stoppedState M 0 p.1 : ℝ) / n))

private theorem floor_eq_arrivalIndex (t : ℝ) (ht : 0 ≤ t) :
    ⌊t⌋₊ = arrivalIndex (fun j : ℕ => (j : ℝ)) t := by
  symm
  apply (arrivalIndex_eq_iff Nat.strictMono_cast tendsto_natCast_atTop_atTop t _).mpr
  exact ⟨Or.inr (Nat.floor_le ht), by simpa only [Nat.cast_succ] using Nat.lt_floor_add_one t⟩

private noncomputable def sampledFloorPath (a : ℕ → ℝ) (M n : ℕ) (H : ℝ)
    (p : Carrier) : D H ℝ where
  toFun t := (stoppedState M ⌊a n * t.1⌋₊ p.1 : ℝ) / n
  isCadlag' := by
    by_cases han : 0 < a n
    · have he (t : Icc (0 : ℝ) H) := floor_eq_arrivalIndex _ (mul_nonneg han.le t.2.1)
      let u (t : Icc (0 : ℝ) H) := a n * t.1
      have hu : Continuous u := continuous_const.mul continuous_subtype_val
      have hm : StrictMono u := fun s t h =>
        mul_lt_mul_of_pos_left (show s.1 < t.1 from h) han
      simp only [he]
      exact isCadlag_arrivalIndex_comp hu hm Nat.strictMono_cast tendsto_natCast_atTop_atTop
        (fun k => (stoppedState M k p.1 : ℝ) / n)
    · have he (t : Icc (0 : ℝ) H) : ⌊a n * t.1⌋₊ = 0 :=
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt han) t.2.1)
      simpa only [he] using
        (IsCadlag.const (c := (stoppedState M 0 p.1 : ℝ) / n) :
          IsCadlag (fun _ : Icc (0 : ℝ) H => (stoppedState M 0 p.1 : ℝ) / n))

private theorem measurable_sampledPoissonPath (a : ℕ → ℝ) (M n : ℕ) (H : ℝ) :
    Measurable (sampledPoissonPath a M n H) := by
  apply AbsorbedConvergenceAux.measurable_path_of_eval
  intro t
  exact ((measurable_of_countable (fun j : ℕ => (j : ℝ) / n)).comp
    (measurable_stoppedState M measurable_fst
      (measurable_expCount.comp (measurable_snd.prodMk measurable_const))))

private theorem measurable_sampledFloorPath (a : ℕ → ℝ) (M n : ℕ) (H : ℝ) :
    Measurable (sampledFloorPath a M n H) := by
  apply AbsorbedConvergenceAux.measurable_path_of_eval
  intro t
  exact (measurable_of_countable (fun j : ℕ => (j : ℝ) / n)).comp
    (measurable_stoppedState M measurable_fst measurable_const)

private theorem sampledLogPath_link {a : ℕ → ℝ}
    (ha : ∀ j, 1 ≤ j → 0 < a j) (M : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (p : Carrier) (hp : p ∈ goodPair a) (u : ℝ≥0) :
    let L := sampledLogPath ha M n p hp
    let c := ∫ v in Ioc 0 (u : ℝ),
      (if M < ⌊(n : ℝ) * Real.exp (L.1 v.toNNReal)⌋₊
        then a ⌊(n : ℝ) * Real.exp (L.1 v.toNNReal)⌋₊ else 0) / a n
    let j := stoppedState M (expCount p.2 (a n * c)) p.1
    (n : ℝ) * Real.exp (L.1 u) = if M = 0 ∧ j = 0 then 1 / 2 else max 1 (j : ℝ) := by
  intro L c j
  let m := arrivalIndex (rawTime a M p) u
  have hc : c = ∫ v in 0..(u : ℝ),
      rawRateAtIndex a M n p.1 (arrivalIndex (rawTime a M p) v) := by
    rw [intervalIntegral.integral_of_le (μ := volume)
      (f := fun v => rawRateAtIndex a M n p.1 (arrivalIndex (rawTime a M p) v))
      (show (0 : ℝ) ≤ (u : ℝ) from u.2)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    simpa only [L, sampledLogPath, Real.coe_toNNReal _ hv.1.le] using
      rawRateAtIndex_eq (a := a) hn M (arrivalIndex (rawTime a M p) v) p.1
  have hi : expCount p.2 (a n * c) =
      (min (m : WithTop ℕ)
        (hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0 p.1)).untopA := by
    rw [hc]
    exact count_integral_rate ha (ha n hn) hp.1 (hp.2 M) u.2
  have hj : j = stoppedState M m p.1 := by
    dsimp only [j]
    rw [hi]
    let τ := hittingAfter (fun k (x : ℕ → ℕ) => x k) (Iic M) 0 p.1
    change p.1 (min (((min (m : WithTop ℕ) τ).untopA : ℕ) : WithTop ℕ) τ).untopA = _
    have hf := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left (m : WithTop ℕ) τ)
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hf
    have hcast : ((min (m : WithTop ℕ) τ).untopA : WithTop ℕ) = min (m : WithTop ℕ) τ := by
      rw [← hk]
      rfl
    rw [hcast, min_assoc, min_self]
    rfl
  rw [hj]
  exact exp_logState M hn _

end BGW.Probability.TimeChange.Lamperti
