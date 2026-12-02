/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Probability.CompetingClocksAuxLaw
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxLattice
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxOrbit
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxGap
import all BGW.Probability.TimeChange.LogJumpGeneratorAuxLampertiHolding

/-!
# Transport from the Lamperti coupling to the stopped [BertoinKortchemski2016] source

The stopped logarithmic trajectory has the normalized cemetery jump kernel. The independent
Poisson clock supplies the independent unit exponential gaps.
-/

open Filter MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal NNReal ProbabilityTheory

namespace BGW.Probability.TimeChange.LogJumpApproximationLampertiTransport

open BGW.Skorokhod Lamperti LogJumpApproximationOrbit LogJumpApproximationLampertiHolding

private theorem stopped_rate (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    {n j : ℕ} (hn : 0 < n) (hj : 0 < j) (M : ℕ) :
    cemeteryRate (stoppedRateData data M) n (encode n j) =
      ENNReal.ofReal (stoppedLampertiRate data.a M j) := by
  let _ : IsMarkovKernel (stoppedRateData data M).P := ‹IsMarkovKernel data.P›
  exact rate_encode (stoppedRateData data M) hn hj

private theorem stopped_row (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) {M n j : ℕ} (hn : 0 < n) (hj : 0 < j)
    (Q : MinimalCemeteryProcess (stoppedRateData data M) n 0) :
    Q.jumpKernel (encode n j) =
      if j ≤ M then Measure.dirac (encode n j) else (data.P j).map (encode n) := by
  rw [Q.jumpKernel_apply, stopped_rate data hn hj M]
  by_cases hjM : j ≤ M
  · simp [hjM]
  · have hq₀ : ENNReal.ofReal (data.a j) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (hpos j (by omega))
    rw [stoppedLampertiRate_of_lt (lt_of_not_ge hjM), ite_eq_right hq₀, ite_eq_right hjM,
      jumpMeasure_encode (stoppedRateData data M) hn hj]
    change (ENNReal.ofReal (data.a j))⁻¹ •
      (ENNReal.ofReal (stoppedLampertiRate data.a M j) • (data.P j).map (encode n)) = _
    rw [stoppedLampertiRate_of_lt (lt_of_not_ge hjM),
      smul_smul, ENNReal.inv_mul_cancel hq₀ ENNReal.ofReal_ne_top, one_smul]

set_option maxHeartbeats 800000 in
-- The finite-history comparison elaborates two composition-product kernels.
private theorem stopped_chain_law (data : LogJumpGeneratorData) [IsMarkovKernel data.P]
    (hdata : data.Valid) (hpos : ∀ j, 1 ≤ j → 0 < data.a j) (M : ℕ) {n : ℕ} (hn : 0 < n)
    (Q : MinimalCemeteryProcess (stoppedRateData data M) n 0) :
    (canonicalChainMeasure data.P n).map (fun z k => encode n (stoppedState M k z)) =
      canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (0 : ℝ) := by
  let μ := canonicalChainMeasure data.P n
  let Y (z : ℕ → ℕ) k := encode n (stoppedState M k z)
  let _ := Q.jumpKernel_markov
  have hencode : Measurable (encode n) := measurable_of_countable _
  have hY : Measurable Y := Measurable.of_eval fun k =>
    hencode.comp (measurable_stoppedState M measurable_id measurable_const)
  have hzero : ∀ᵐ z ∂μ, Y z 0 = (0 : ℝ) := by
    filter_upwards [ae_apply_zero_canonicalChainMeasure data.P n] with z hz
    change encode n (stoppedState M 0 z) = _
    rw [show stoppedState M 0 z = z 0 from stoppedProcess_eq_of_le bot_le, hz]
    simp [encode]
  change μ.map Y = _
  unfold canonicalCemeteryChainLaw
  apply BGW.Probability.CompetingClocksAux.map_eq_trajMeasure_of_pair_law μ Y hY _ hzero
  intro k
  let f (u : Finset.Iic k → ℕ) (l : Finset.Iic k) := encode n (latticePrefixValue M u l)
  let g (u : Finset.Iic k → ℕ) v := encode n (latticePrefixNext M u v)
  let K := canonicalChainKernel data.P k
  let L := Q.jumpKernel.comap (fun u : Finset.Iic k → WithTop ℝ => u ⟨k, by simp⟩)
    (measurable_pi_apply _)
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable (fun p : (Finset.Iic k → ℕ) × ℕ => g p.1 p.2) :=
    measurable_of_countable _
  have hF : Measurable (fun p : (Finset.Iic k → ℕ) × ℕ => (f p.1, g p.1 p.2)) :=
    (hf.comp measurable_fst).prodMk hg
  have hraw : μ.map (fun z => (frestrictLe k z, z (k + 1))) = μ.map (frestrictLe k) ⊗ₘ K := by
    change (Kernel.trajMeasure (X := fun _ : ℕ => ℕ) (Measure.dirac n)
      (canonicalChainKernel data.P)).map _ = _ ⊗ₘ canonicalChainKernel data.P k
    exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ => ℕ) (a := k) (μ₀ := Measure.dirac n)
      (κ := canonicalChainKernel data.P)).symm
  have hpoint (z : ℕ → ℕ) : (frestrictLe k (Y z), Y z (k + 1)) =
      (f (frestrictLe k z), g (frestrictLe k z) (z (k + 1))) := by
    apply Prod.ext
    · funext l
      exact congrArg (encode n) (latticePrefixValue_eq M z l).symm
    · exact congrArg (encode n) (latticePrefixNext_eq M z).symm
  have hhist : ∀ᵐ u ∂μ.map (frestrictLe k), ∀ l, 0 < u l := by
    exact (ae_map_iff (measurable_frestrictLe k).aemeasurable
      (p := fun u : Finset.Iic k → ℕ => ∀ l, 0 < u l)
      (MeasurableSet.of_discrete)).mpr
      ((ae_positive_chain data hdata hn).mono fun _ hz (l : Finset.Iic k) => hz l.val)
  change μ.map (fun z => (frestrictLe k (Y z), Y z (k + 1))) =
    μ.map (fun z => frestrictLe k (Y z)) ⊗ₘ L
  simp_rw [hpoint]
  rw [show (fun z => frestrictLe k (Y z)) = f ∘ frestrictLe k from
    funext fun z => congrArg Prod.fst (hpoint z)]
  rw [← Measure.map_map hf (measurable_frestrictLe k)]
  change μ.map ((fun p : (Finset.Iic k → ℕ) × ℕ => (f p.1, g p.1 p.2)) ∘
    fun z => (frestrictLe k z, z (k + 1))) = _
  rw [← Measure.map_map hF ((measurable_frestrictLe k).prodMk (measurable_pi_apply _)), hraw]
  apply lattice_map_compProd_with_base _ K L f g hf hg
  intro s hs
  filter_upwards [hhist] with u hu
  let l : Finset.Iic k := ⟨k, by simp⟩
  change (data.P (u l)).map (fun v => (f u, g u v)) s =
    Q.jumpKernel (encode n (latticePrefixValue M u l)) (Prod.mk (f u) ⁻¹' s)
  by_cases h : HasLatticePrefixLow M u l
  · have hlow : latticePrefixValue M u l ≤ M := by
      simp only [latticePrefixValue, h, dite_true]
      exact (Nat.find_spec h).2
    have hpositive : 0 < latticePrefixValue M u l := by
      simp only [latticePrefixValue, h, dite_true]
      exact hu _
    rw [stopped_row data hpos hn hpositive Q, ite_eq_left hlow]
    have hg' : g u = fun _ => encode n (latticePrefixValue M u l) := by
      funext v
      simp [g, l, latticePrefixNext, h]
    rw [hg', Measure.map_const, measure_univ, one_smul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_prodMk_left hs)]
    rfl
  · have hhigh : ¬u l ≤ M := fun hlow => h ⟨k, le_rfl, hlow⟩
    have hval : latticePrefixValue M u l = u l := by simp [latticePrefixValue, h]
    have hg' : g u = encode n := by
      funext v
      simp [g, l, latticePrefixNext, h]
    rw [hval, stopped_row data hpos hn (hu l) Q, ite_eq_right hhigh, hg',
      Measure.map_apply (measurable_const.prodMk hencode) hs,
      Measure.map_apply hencode (measurable_prodMk_left hs)]
    rfl

private noncomputable def source {Ω : Type*} [MeasurableSpace Ω] (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] {n : ℕ} (C : LampertiCoupling Ω data.P data.a n) (M : ℕ)
    (w : Ω) : (ℕ → WithTop ℝ) × (ℕ → ℝ) :=
  (fun k => encode n (stoppedState M k (C.chain w)), clockGaps (C.clock w))

private theorem measurable_source {Ω : Type*} [MeasurableSpace Ω]
    (data : LogJumpGeneratorData) [IsMarkovKernel data.P] {n : ℕ}
    (C : LampertiCoupling Ω data.P data.a n) (M : ℕ) : Measurable (source data C M) := by
  exact (Measurable.of_eval fun _ => (measurable_of_countable (encode n)).comp
    (measurable_stoppedState M C.measurable_chain measurable_const)).prodMk
    (measurable_couplingGaps C)

private theorem source_law {Ω : Type*} [MeasurableSpace Ω] (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] (hdata : data.Valid) (hpos : ∀ j, 1 ≤ j → 0 < data.a j)
    {n : ℕ} (C : LampertiCoupling Ω data.P data.a n) (hn : 0 < n) (M : ℕ)
    (Q : MinimalCemeteryProcess (stoppedRateData data M) n 0) :
    (C.law : Measure Ω).map (source data C M) =
      (canonicalCemeteryChainLaw Q.jumpKernel Q.jumpKernel_markov (0 : ℝ)).prod
        iidUnitExponentialLaw := by
  let μ := canonicalChainMeasure data.P n
  let ν := iidUnitExponentialLaw
  let E (z : ℕ → ℕ) k := encode n (stoppedState M k z)
  have hE : Measurable E := Measurable.of_eval fun _ =>
    (measurable_of_countable (encode n)).comp
      (measurable_stoppedState M measurable_id measurable_const)
  let F (w : Ω) := (C.chain w, clockGaps (C.clock w))
  have hF : Measurable F := C.measurable_chain.prodMk (measurable_couplingGaps C)
  let _ : IsProbabilityMeasure ν :=
    BGW.Probability.JumpHold.isProbabilityMeasure_unitExponentialLaw
  change (C.law : Measure Ω).map (Prod.map E id ∘ F) = _
  rw [← Measure.map_map (hE.prodMap measurable_id) hF, couplingGaps_prod C,
    show (C.law : Measure Ω).map (fun w => clockGaps (C.clock w)) = ν from
      map_clockGaps C.clock_poisson]
  rw [← Measure.map_prod_map μ ν hE measurable_id, Measure.map_id]
  exact congrArg (fun η => η.prod ν) (stopped_chain_law data hdata hpos M hn Q)

set_option maxHeartbeats 800000 in
-- The pathwise comparison normalizes a dependent first-jump index.
private theorem path_value_eq {Ω : Type*} [MeasurableSpace Ω] (data : LogJumpGeneratorData)
    [IsMarkovKernel data.P] {n : ℕ} (C : LampertiCoupling Ω data.P data.a n)
    (hn : 1 ≤ n) (hpos : ∀ j, 1 ≤ j → 0 < data.a j) (M : ℕ) (w : Ω)
    (hx : ∀ j, 0 < C.chain w j) (hg : clockGaps (C.clock w) ∈ goodGaps)
    (hz : ∀ t : ℝ, (expCount (clockGaps (C.clock w)) t : ℝ) = C.clock w t) (u : ℝ≥0)
    (hfinite : minimalCemeteryPathValue (source data C M w).1
      (cemeteryRate (stoppedRateData data M) n) (source data C M w).2 u ≠ ⊤) :
    minimalCemeteryPathValue (source data C M w).1
      (cemeteryRate (stoppedRateData data M) n) (source data C M w).2 u =
        ((C.logPath M w).1 u : WithTop ℝ) := by
  classical
  let x := C.chain w
  let z := clockGaps (C.clock w)
  let τ : WithTop ℕ := chainHit M x
  let r := cemeteryRate (stoppedRateData data M) n
  let J := cemeteryJumpTime (source data C M w).1 r z
  let S (k : ℕ) := ∑ j ∈ Finset.range k, z j / data.a (x j)
  let c := data.a n * lampertiCappedIntegral data.a M n (C.logPath M w) u
  have ht : ∃ k, ENNReal.ofReal (u : ℝ) < J (k + 1) := by
    by_contra h
    exact hfinite (dite_eq_right h)
  let k := Nat.find ht
  have hupper : ENNReal.ofReal (u : ℝ) < J (k + 1) := Nat.find_spec ht
  have hbelow (j : ℕ) (hj : j < k) : J (j + 1) ≤ ENNReal.ofReal (u : ℝ) :=
    le_of_not_gt (Nat.find_min ht hj)
  have hlower : J k ≤ ENNReal.ofReal (u : ℝ) := by
    cases hk : k with
    | zero => simp [J, cemeteryJumpTime]
    | succ l => exact hbelow l (by omega)
  have hst (j : ℕ) (hj : (j : WithTop ℕ) ≤ τ) : stoppedState M j x = x j :=
    stoppedProcess_eq_of_le hj
  have hstop (l j : ℕ) (hl : τ = (l : WithTop ℕ)) (hlj : l ≤ j) :
      stoppedState M j x = x l := by
    change x (min (j : WithTop ℕ) τ).untopA = _
    have hmin : min (j : WithTop ℕ) τ = (l : WithTop ℕ) := by
      rw [hl]
      exact min_eq_right (WithTop.coe_le_coe.mpr hlj)
    exact congrArg (fun t : WithTop ℕ => x t.untopA) hmin
  have hstopRate (l : ℕ) (hl : τ = (l : WithTop ℕ)) : J (l + 1) = ⊤ := by
    have hlM : x l ≤ M := by
      have hm := hittingAfter_mem_set_of_ne_top (hl.trans_ne WithTop.coe_ne_top)
      change x τ.untopA ≤ M at hm
      rwa [hl] at hm
    change (∑ j ∈ Finset.range (l + 1),
      ENNReal.ofReal (z j) / r (encode n (stoppedState M j x))) = ⊤
    rw [Finset.sum_range_succ, hstop l l hl le_rfl]
    dsimp only [r, x]
    rw [stopped_rate data hn (hx l) M,
      stoppedLampertiRate_of_le hlM, ENNReal.ofReal_zero,
      ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr (hg.1 l)), add_top]
  have hk : (k : WithTop ℕ) ≤ τ := by
    by_contra! h
    obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt h)
    have hlk := WithTop.coe_lt_coe.mp (hl ▸ h)
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (hstopRate l hl.symm ▸ hbelow l hlk))
  have hJ (j : ℕ) (hj : (j : WithTop ℕ) ≤ τ) : J j = ENNReal.ofReal (S j) := by
    have hposRate (l : ℕ) : 0 < data.a (x l) := hpos _ (hx l)
    have hlive (l : ℕ) (hl : l ∈ Finset.range j) : (l : WithTop ℕ) < τ :=
      (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hl)).trans_le hj
    change (∑ l ∈ Finset.range j, ENNReal.ofReal (z l) /
      r (encode n (stoppedState M l x))) = _
    dsimp only [S]
    rw [ENNReal.ofReal_sum_of_nonneg (fun l _ => div_nonneg (hg.1 l).le (hposRate l).le)]
    apply Finset.sum_congr rfl
    intro l hl
    have hm : M < x l :=
      lt_of_not_ge (notMem_of_lt_hittingAfter (hlive l hl) (Nat.zero_le _))
    rw [hst l (hlive l hl).le]
    dsimp only [r, x]
    rw [stopped_rate data hn (hx l) M, stoppedLampertiRate_of_lt hm,
      ENNReal.ofReal_div_of_pos (hposRate l)]
  have hlevel := raw_arrival_level (M := M) C w hn hpos z hg hz
  have hlow : arrivals z k ≤ c := (hlevel k hk u).mpr (by
    rw [hJ k hk] at hlower
    exact (ENNReal.ofReal_le_ofReal_iff u.2).mp hlower)
  have hc : 0 ≤ c := (arrivals_nonneg z k).trans hlow
  have hcount : k ≤ expCount z c := (le_expCount_iff hc).mpr hlow
  have hstate : stoppedState M (expCount z c) x = stoppedState M k x := by
    by_cases he : (k : WithTop ℕ) = τ
    · rw [hstop k _ he.symm hcount, hstop k k he.symm le_rfl]
    · have hs : ((k + 1 : ℕ) : WithTop ℕ) ≤ τ := by
        have hlt := lt_of_le_of_ne hk he
        cases hτ : τ with
        | top => exact le_top
        | coe l =>
          rw [hτ] at hlt
          exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (WithTop.coe_lt_coe.mp hlt))
      have hhi : c < arrivals z (k + 1) := by
        apply lt_of_not_ge
        intro h
        have hu := (hlevel (k + 1) hs u).mp h
        apply hupper.not_ge
        rw [hJ _ hs]
        exact ENNReal.ofReal_le_ofReal hu
      rw [expCount_arrival z hlow hhi]
  have hl (j : ℕ) : 0 < stoppedState M j x := hx _
  let j := stoppedState M k x
  have h₁ : (1 : ℝ) ≤ j := by exact_mod_cast hl k
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : ¬ (M = 0 ∧ j = 0) := fun h => (hl k).ne' h.2
  have heval := C.logPath_eval M w u hn
  change (n : ℝ) * Real.exp ((C.logPath M w).1 u) =
    if M = 0 ∧ (stoppedState M ⌊C.clock w c⌋₊ x : ℝ) = 0 then 1 / 2
    else max 1 (stoppedState M ⌊C.clock w c⌋₊ x : ℝ) at heval
  rw [← hz, Nat.floor_natCast, hstate] at heval
  change (n : ℝ) * Real.exp ((C.logPath M w).1 u) =
    (if M = 0 ∧ (j : ℝ) = 0 then 1 / 2 else max 1 (j : ℝ)) at heval
  have hmatch : (C.logPath M w).1 u = logState M n j := by
    apply Real.exp_injective
    have h := exp_logState M hn j
    simp only [ite_eq_right hne, max_eq_right h₁] at h
    simp only [Nat.cast_eq_zero, ite_eq_right hne, max_eq_right h₁] at heval
    exact mul_left_cancel₀ (zero_lt_one.trans_le hn₁).ne' (heval.trans h.symm)
  have hlog : Real.log j - Real.log n = logState M n j := by
    unfold logState
    rw [ite_eq_right hne, max_eq_right h₁, max_eq_right hn₁,
      Real.log_div (zero_lt_one.trans_le h₁).ne' (zero_lt_one.trans_le hn₁).ne']
  calc
    _ = (source data C M w).1 k := dite_eq_left ht
    _ = (logState M n j : WithTop ℝ) := congrArg (fun y : ℝ => (y : WithTop ℝ)) hlog
    _ = _ := congrArg (fun y : ℝ => (y : WithTop ℝ)) hmatch.symm

private theorem map_restrict_eq_of_transport {Ω : Type*} [MeasurableSpace Ω]
    (data : LogJumpGeneratorData) [IsMarkovKernel data.P] (hdata : data.Valid)
    {n : ℕ} (C : LampertiCoupling Ω data.P data.a n) (hn : 1 ≤ n)
    (hpos : ∀ j, 1 ≤ j → 0 < data.a j) (M : ℕ) (T : ℝ≥0)
    (Q : MinimalCemeteryProcess (stoppedRateData data M) n 0)
    (F : CemeteryPath (T : ℝ) → D (T : ℝ) ℝ) (hF : Measurable F)
    (htransport : ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))),
      ∀ t, F p t = (p.1 t).recTopCoe 0 id)
    (havoid : ∀ᵐ p ∂(Q.law T : Measure (CemeteryPath (T : ℝ))),
      ∀ t, p.1 t ≠ ⊤) :
    (C.law : Measure Ω).map (fun w => DLoc.restrict T (C.logPath M w)) =
      (Q.law T : Measure (CemeteryPath (T : ℝ))).map F := by
  let μ := (C.law : Measure Ω)
  let G := source data C M
  have hG := measurable_source data C M
  have hG' := source_law data hdata hpos C hn M Q
  have hQ := Q.law_eq T
  rw [← hG', Measure.map_map (Q.measurable_path T) hG] at hQ
  have he := Q.path_eval T
  rw [← hG'] at he
  have hchain := ae_positive_chain data hdata (i := n) hn
  rw [← C.chain_law] at hchain
  have hgaps : ∀ᵐ w ∂μ, clockGaps (C.clock w) ∈ goodGaps := by
    have h : ∀ᵐ z ∂iidUnitExponentialLaw, z ∈ goodGaps := ae_goodGaps
    have hm : μ.map (fun w => clockGaps (C.clock w)) = iidUnitExponentialLaw :=
      map_clockGaps C.clock_poisson
    rw [← hm] at h
    exact ae_of_ae_map (measurable_couplingGaps C).aemeasurable h
  rw [hQ, Measure.map_map hF ((Q.measurable_path T).comp hG)]
  apply Measure.map_congr
  rw [hQ] at htransport havoid
  have hp : AEMeasurable (Q.path T ∘ G) μ :=
    ((Q.measurable_path T).comp hG).aemeasurable
  filter_upwards [ae_of_ae_map hp htransport, ae_of_ae_map hp havoid,
    ae_of_ae_map hG.aemeasurable he, ae_of_ae_map C.measurable_chain.aemeasurable hchain,
    hgaps, ae_clockGaps_recover C.clock_poisson] with w hw ha he hx hg hz
  ext t
  have hf : minimalCemeteryPathValue (G w).1 (cemeteryRate (stoppedRateData data M) n)
      (G w).2 (t : ℝ) ≠ ⊤ := he t ▸ ha t
  have hval := path_value_eq data C hn hpos M w hx hg hz ⟨t, t.2.1⟩ hf
  change (C.logPath M w).1 ⟨t, t.2.1⟩ = F (Q.path T (G w)) t
  have hwt := hw t
  change F (Q.path T (G w)) t = ((Q.path T (G w)).1 t).recTopCoe 0 id at hwt
  have hq : (Q.path T (G w)).1 t = ((C.logPath M w).1 ⟨t, t.2.1⟩ : WithTop ℝ) :=
    (he t).trans hval
  rw [hwt, hq]
  rfl

end BGW.Probability.TimeChange.LogJumpApproximationLampertiTransport
