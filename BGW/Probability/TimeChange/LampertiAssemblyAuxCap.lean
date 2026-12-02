/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.TimeChange.LampertiAssemblyAuxRestart
import all BGW.Probability.TimeChange.LampertiAssemblyAuxPoisson
import all BGW.Probability.TimeChange.LampertiAssemblyAuxIntegral
import all BGW.Probability.TimeChange.AbsorptionTimeConvergence
import BGW.Probability.TimeChange.AbsorbedConvergenceAux

/-!
# The bounded raw cap on the chain and arrival product

Clipping the raw cap at a deterministic arrival index gives a finite stopping index on every
product trajectory. The clipping agrees with the original cap when the chain absorbs before
that index.
-/

open Filter MeasureTheory ProbabilityTheory Set
open BGW.Probability BGW.Probability.TimeChange.AbsorbedConvergenceAux
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace BGW.Probability.TimeChange.Lamperti

local notation "ChainFiltration" => Filtration.piLE (X := fun _ : ℕ => ℕ)

private noncomputable abbrev arrivals (z : ℕ → ℝ) :=
  RealWalk.partialSum (regularGaps z)

private theorem arrivals_strictMono (z : ℕ → ℝ) : StrictMono (arrivals z) :=
  strictMono_partialSum_of_pos (regularGaps_good z).1

private theorem arrivals_zero (z : ℕ → ℝ) : arrivals z 0 = 0 := by
  simp [arrivals, RealWalk.partialSum]

private theorem arrivals_nonneg (z : ℕ → ℝ) (k : ℕ) : 0 ≤ arrivals z k :=
  arrivals_zero z ▸ (arrivals_strictMono z).monotone (Nat.zero_le k)

private theorem expCount_arrival (z : ℕ → ℝ) {k : ℕ} {t : ℝ}
    (hlo : arrivals z k ≤ t) (hhi : t < arrivals z (k + 1)) :
    expCount z t = k :=
  (arrivalIndex_eq_iff (arrivals_strictMono z) (regularGaps_good z).2 t k).mpr
    ⟨Or.inr hlo, hhi⟩

private theorem expCount_at_arrival (z : ℕ → ℝ) (k : ℕ) : expCount z (arrivals z k) = k :=
  expCount_arrival z le_rfl ((arrivals_strictMono z) (Nat.lt_succ_self k))

private theorem le_expCount_iff {z : ℕ → ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    k ≤ expCount z t ↔ arrivals z k ≤ t := by
  have hi := (arrivalIndex_eq_iff (arrivals_strictMono z) (regularGaps_good z).2 t
    (expCount z t)).mp rfl
  constructor
  · intro h
    apply ((arrivals_strictMono z).monotone h).trans
    rcases hi.1 with hzero | hlo
    · simpa only [hzero, arrivals_zero] using ht
    · exact hlo
  · intro h
    by_contra! hlt
    exact hi.2.not_ge (((arrivals_strictMono z).monotone (Nat.succ_le_of_lt hlt)).trans h)

private theorem coe_stoppedIndex (M k : ℕ) (x : ℕ → ℕ) :
    (stoppedIndex M k x : WithTop ℕ) = min (k : WithTop ℕ) (chainHit M x) := by
  let v := min (k : WithTop ℕ) (chainHit M x)
  have hf : v ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp hf
  change (v.untopA : WithTop ℕ) = v
  rw [← hj]
  rfl

private noncomputable def capIndex (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : ℕ :=
  stoppedIndex M (finiteRawIndex a q T p.1 (regularGaps p.2)) p.1

private theorem capIndex_le (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : capIndex a M q T p ≤ q :=
  (stoppedIndex_le M _ p.1).trans (Nat.findGreatest_le _)

private theorem capIndex_le_hit (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : (capIndex a M q T p : WithTop ℕ) ≤ chainHit M p.1 := by
  rw [capIndex, coe_stoppedIndex]
  exact min_le_right _ _

private theorem capIndex_isStoppingTime (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (z : ℕ → ℝ) :
    IsStoppingTime ChainFiltration (fun x => (capIndex a M q T (x, z) : WithTop ℕ)) := by
  simp only [capIndex, coe_stoppedIndex]
  exact (isStoppingTime_finiteRawIndex (regularGaps_good z).1 q T).min
    isStoppingTime_chain_hit

private theorem measurable_capIndex (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0) :
    Measurable (capIndex a M q T) := by
  have hm (k : ℕ) : MeasurableSet {p | capIndex a M q T p ≤ k} := by
    have he : {p | capIndex a M q T p ≤ k} =
        {p | q ≤ k ∨ (T : ℝ) < prefixRawTime a p.1 (regularGaps p.2) (k + 1)} ∪
          {p | chainHit M p.1 ≤ (k : WithTop ℕ)} := by
      ext p
      change capIndex a M q T p ≤ k ↔ (_ ∨ _) ∨ chainHit M p.1 ≤ (k : WithTop ℕ)
      have hcast : (capIndex a M q T p : WithTop ℕ) ≤ (k : WithTop ℕ) ↔
          capIndex a M q T p ≤ k := WithTop.coe_le_coe
      refine hcast.symm.trans ?_
      simp only [capIndex, coe_stoppedIndex, min_le_iff]
      exact or_congr_left (WithTop.coe_le_coe.trans
        (finiteRawIndex_le_iff (regularGaps_good p.2).1 q k T))
    rw [he]
    have hr := (measurable_prefixRawTime a (k + 1)).comp
      (measurable_fst.prodMk (measurable_regularGaps.comp measurable_snd))
    have htime : MeasurableSet {p : (ℕ → ℕ) × (ℕ → ℝ) | q ≤ k ∨ (T : ℝ) <
        prefixRawTime a p.1 (regularGaps p.2) (k + 1)} := by
      by_cases hq : q ≤ k
      · simp only [hq, true_or, ofPred_true, MeasurableSet.univ]
      · simpa only [hq, false_or, Function.comp_def] using measurableSet_lt measurable_const hr
    exact htime.union ((Filtration.le _ _ _ (isStoppingTime_chain_hit.measurableSet_le k)).preimage
      measurable_fst)
  apply measurable_to_countable'
  intro k
  cases k with
  | zero => simpa only [preimage, mem_singleton_iff, Nat.le_zero] using hm 0
  | succ k =>
    have he : (capIndex a M q T) ⁻¹' {k + 1} =
        {p | capIndex a M q T p ≤ k + 1} \ {p | capIndex a M q T p ≤ k} := by
      ext p
      change capIndex a M q T p = k + 1 ↔
        capIndex a M q T p ≤ k + 1 ∧ ¬capIndex a M q T p ≤ k
      omega
    rw [he]
    exact (hm (k + 1)).diff (hm k)

private theorem prefixRawTime_at_capIndex (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) :
    prefixRawTime a p.1 (regularGaps p.2) (capIndex a M q T p) ≤ T := by
  let j := finiteRawIndex a q T p.1 (regularGaps p.2)
  apply ((prefixRawTime_strictMono a p.1 (regularGaps_good p.2).1).monotone
    (stoppedIndex_le M j p.1)).trans
  by_cases hj : j = 0
  · rw [hj, prefixRawTime, Finset.range_zero, Finset.sum_empty]
    exact NNReal.coe_nonneg T
  · exact Nat.findGreatest_of_ne_zero rfl hj

private theorem rawCap_lt_next {a : ℕ → ℝ} {M q : ℕ} {T : ℝ≥0}
    {p : (ℕ → ℕ) × (ℕ → ℝ)} {j : ℕ} (hj : j = capIndex a M q T p)
    (hq : j < q) (hh : (j : WithTop ℕ) < chainHit M p.1) :
    (T : ℝ) < prefixRawTime a p.1 (regularGaps p.2) (j + 1) := by
  have hidx : finiteRawIndex a q T p.1 (regularGaps p.2) = j := by
    have hmin := congrArg (fun k : ℕ => (k : WithTop ℕ)) hj
    rw [capIndex, coe_stoppedIndex] at hmin
    exact WithTop.coe_injective
      ((min_eq_iff.mp hmin.symm).resolve_right (fun h => hh.ne h.1.symm)).1
  have h := (finiteRawIndex_le_iff (regularGaps_good p.2).1 q j T).mp hidx.le
  exact h.resolve_left hq.not_ge

private noncomputable def capCountTime (a : ℕ → ℝ) (M q : ℕ) (T : ℝ≥0)
    (p : (ℕ → ℕ) × (ℕ → ℝ)) : ℝ :=
  let k := capIndex a M q T p
  arrivals p.2 k + if k < q ∧ M < p.1 k then
    (T - prefixRawTime a p.1 (regularGaps p.2) k) * a (p.1 k) else 0

private theorem capCountTime_bounds {a : ℕ → ℝ} {M : ℕ} (ha : ∀ j, M < j → 0 < a j)
    (q : ℕ) (T : ℝ≥0) (p : (ℕ → ℕ) × (ℕ → ℝ)) :
    let k := capIndex a M q T p
    arrivals p.2 k ≤ capCountTime a M q T p ∧
      capCountTime a M q T p < arrivals p.2 (k + 1) := by
  intro k
  unfold capCountTime
  change _ ≤ arrivals p.2 k + (if k < q ∧ M < p.1 k then _ else _) ∧
      arrivals p.2 k + (if k < q ∧ M < p.1 k then _ else _) < _
  split_ifs with h
  · have hh : (k : WithTop ℕ) < chainHit M p.1 := by
      refine lt_of_le_of_ne (capIndex_le_hit a M q T p) ?_
      intro he
      have hle := hittingAfter_mem_set_of_ne_top (he.symm.trans_ne WithTop.coe_ne_top)
      change p.1 (chainHit M p.1).untopA ≤ M at hle
      rw [← he, show ((k : WithTop ℕ).untopA) = k from rfl] at hle
      exact h.2.not_ge hle
    refine ⟨le_add_of_nonneg_right (mul_nonneg
      (sub_nonneg.mpr (prefixRawTime_at_capIndex a M q T p)) (ha _ h.2).le), ?_⟩
    have ht := rawCap_lt_next rfl h.1 hh
    have hstep : prefixRawTime a p.1 (regularGaps p.2) (k + 1) =
        prefixRawTime a p.1 (regularGaps p.2) k + regularGaps p.2 k / a (p.1 k) := by
      unfold prefixRawTime
      rw [Finset.sum_range_succ, ite_eq_left (ha _ h.2)]
    rw [hstep] at ht
    have hlt := (lt_div_iff₀ (ha _ h.2)).mp (sub_lt_iff_lt_add.mpr (by
      simpa only [add_comm] using ht))
    change _ < RealWalk.partialSum (regularGaps p.2) (k + 1)
    rw [RealWalk.partialSum, Finset.sum_range_succ]
    exact add_lt_add_right hlt _
  · rw [add_zero]
    exact ⟨le_rfl, (arrivals_strictMono p.2) (Nat.lt_succ_self k)⟩

end BGW.Probability.TimeChange.Lamperti
