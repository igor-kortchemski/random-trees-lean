/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.RandomGrowth.KendallEmbeddingAux
import all BGW.RandomGrowth.KendallConditionalPoissonAux

/-!
Private birth-sequence representations for Kendall's path embedding.
-/

@[expose] public section

namespace BGW.RandomGrowth.KendallEmbedding

open MeasureTheory ProbabilityTheory Filter
open BGW.Probability
open scoped ENNReal NNReal Topology

/-- Strict-crossing fibers are measurable for arbitrary birth sequences. -/
private theorem measurable_strictCrossing_comp {α : Type*} [MeasurableSpace α]
    (A : α → ℕ → ℝ) (u : α → ℝ) (hA : ∀ n, Measurable fun a => A a n)
    (hu : Measurable u) :
    Measurable fun a => sInf {n : ℕ | u a < A a n} := by
  have hJ (n : ℕ) : Measurable fun a => A a n := hA n
  have hcross (n : ℕ) : MeasurableSet {a | u a < A a n} :=
    measurableSet_lt hu (hJ n)
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | sInf {n : ℕ | u a < A a n} = k}
  cases k with
  | zero =>
      have heq : {a | sInf {n : ℕ | u a < A a n} = 0} =
          {a | u a < A a 0} ∪
            ⋂ n, {a | A a n ≤ u a} := by
        ext a
        simp [Set.eq_empty_iff_forall_notMem, not_lt]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_le (hJ n) hu)
  | succ k =>
      have heq : {a | sInf {n : ℕ | u a < A a n} = k + 1} =
          {a | u a < A a (k + 1)} ∩
            ⋂ j : Fin (k + 1), {a | A a j ≤ u a} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          have hne : {n : ℕ | u a < A a n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_lt.mp
            change (j : ℕ) ∉ {n : ℕ | u a < A a n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | u a < A a n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | u a < A a n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge (hbefore ⟨sInf {n | u a < A a n},
            hlt⟩)) hmem
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_le (hJ j) hu)


private theorem measurable_weakCrossing_comp {α : Type*} [MeasurableSpace α]
    (A : α → ℕ → ℝ) (u : α → ℝ) (hA : ∀ n, Measurable fun a => A a n)
    (hu : Measurable u) :
    Measurable fun a => sInf {n : ℕ | u a ≤ A a n} := by
  have hJ (n : ℕ) : Measurable fun a => A a n := hA n
  have hcross (n : ℕ) : MeasurableSet {a | u a ≤ A a n} :=
    measurableSet_le hu (hJ n)
  apply measurable_to_countable'
  intro k
  change MeasurableSet {a | sInf {n : ℕ | u a ≤ A a n} = k}
  cases k with
  | zero =>
      have heq : {a | sInf {n : ℕ | u a ≤ A a n} = 0} =
          {a | u a ≤ A a 0} ∪
            ⋂ n, {a | A a n < u a} := by
        ext a
        simp [Set.eq_empty_iff_forall_notMem, not_le]
      rw [heq]
      exact (hcross 0).union (MeasurableSet.iInter fun n =>
        measurableSet_lt (hJ n) hu)
  | succ k =>
      have heq : {a | sInf {n : ℕ | u a ≤ A a n} = k + 1} =
          {a | u a ≤ A a (k + 1)} ∩
            ⋂ j : Fin (k + 1), {a | A a j < u a} := by
        ext a
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        constructor
        · intro h
          have hne : {n : ℕ | u a ≤ A a n}.Nonempty :=
            Nat.nonempty_of_sInf_eq_succ h
          refine ⟨?_, ?_⟩
          · rw [← h]
            exact Nat.sInf_mem hne
          · intro j
            apply not_le.mp
            change (j : ℕ) ∉ {n : ℕ | u a ≤ A a n}
            apply Nat.notMem_of_lt_sInf
            simpa [h] using j.isLt
        · rintro ⟨hk, hbefore⟩
          apply le_antisymm (Nat.sInf_le hk)
          by_contra hnot
          have hlt : sInf {n : ℕ | u a ≤ A a n} < k + 1 :=
            Nat.lt_of_not_ge hnot
          have hmem := Nat.sInf_mem
            (show {n : ℕ | u a ≤ A a n}.Nonempty from ⟨k + 1, hk⟩)
          exact (not_lt_of_ge hmem) (hbefore ⟨sInf {n | u a ≤ A a n},
            hlt⟩)
      rw [heq]
      exact (hcross (k + 1)).inter (MeasurableSet.iInter fun j =>
        measurableSet_lt (hJ j) hu)



/-- A path reconstructed from a terminal value and a birth sequence by inverse Kendall time. -/
private noncomputable def inverseBirthPath (lam : ℝ) (z : ℝ × (ℕ → ℝ)) :
    ℝ≥0 → ℕ :=
  fun t => sInf {n : ℕ | z.1 * (Real.exp (lam * (t : ℝ)) - 1) < z.2 n}

/-- Inverse birth-path reconstruction is measurable. -/
private theorem measurable_inverseBirthPath (lam : ℝ) :
    Measurable (inverseBirthPath lam) := by
  apply Measurable.of_eval
  intro t
  exact measurable_strictCrossing_comp Prod.snd
    (fun z => z.1 * (Real.exp (lam * (t : ℝ)) - 1))
    (fun n => (measurable_pi_apply n).comp measurable_snd) (by fun_prop)

/-- The weak-crossing path reversed at the `N`th transformed birth. -/
private noncomputable def reversedBirthPath (lam : ℝ) (N : ℕ)
    (z : ℝ × (ℕ → ℝ)) : ℝ≥0 → ℕ :=
  fun t => sInf {n : ℕ | z.1 * (Real.exp (lam *
    (kendallTime lam z.1 (z.2 N) - (t : ℝ))) - 1) ≤ z.2 n}

/-- Reversed birth-path reconstruction is measurable. -/
private theorem measurable_reversedBirthPath (lam : ℝ) (N : ℕ) :
    Measurable (reversedBirthPath lam N) := by
  apply Measurable.of_eval
  intro t
  have hK : Measurable fun z : ℝ × (ℕ → ℝ) => kendallTime lam z.1 (z.2 N) :=
    (measurable_kendallTime_joint lam).comp
      (measurable_fst.prodMk ((measurable_pi_apply N).comp measurable_snd))
  exact measurable_weakCrossing_comp Prod.snd
    (fun z => z.1 * (Real.exp (lam *
      (kendallTime lam z.1 (z.2 N) - (t : ℝ))) - 1))
    (fun n => (measurable_pi_apply n).comp measurable_snd) (by fun_prop)

/-- The terminal and partial-sum source has the expected product law. -/
private theorem source_birth_map (μ : Measure (ℕ → ℝ)) (ν : Measure ℝ)
    [SFinite μ] [SFinite ν] :
    (μ.prod ν).map (fun z => (z.2, RealWalk.partialSum z.1)) =
      ν.prod (μ.map RealWalk.partialSum) := by
  have hsum : Measurable (RealWalk.partialSum : (ℕ → ℝ) → (ℕ → ℝ)) :=
    Measurable.of_eval RealWalk.measurable_partialSum
  calc
    _ = ((μ.prod ν).map (Prod.map RealWalk.partialSum id)).map Prod.swap := by
      rw [Measure.map_map measurable_swap (hsum.prodMap measurable_id)]
      rfl
    _ = ((μ.map RealWalk.partialSum).prod ν).map Prod.swap := by
      rw [← Measure.map_prod_map _ _ hsum measurable_id, Measure.map_id]
    _ = ν.prod (μ.map RealWalk.partialSum) := Measure.prod_swap

/-- The terminal/transformed-birth factorization in terms of public measures. -/
private theorem terminal_birth_map (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω => (yuleTerminalValue lam ω,
      fun n => yuleTerminalValue lam ω *
        (Real.exp (lam * RealWalk.partialSum ω n) - 1))) =
      (expMeasure 1).prod (((RealWalk.iidLaw
        ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
          ProbabilityMeasure (ℕ → ℝ)) :
          Measure (ℕ → ℝ)).map RealWalk.partialSum) := by
  exact KendallConditionalPoisson.terminal_birth_map lam hlam

/-- An exponential-one sample is almost surely positive. -/
private theorem ae_exp_one_pos : ∀ᵐ e ∂expMeasure (1 : ℝ), 0 < e := by
  have h := ae_forall_pos_of_exponential (expMeasure 1) (fun _ : Unit => id)
    (fun _ => 1) (fun _ => measurable_id) (fun _ => Measure.map_id)
  exact h.mono fun e he => he ()

/-- Nonexplosion gives positive population at every nonnegative time. -/
private theorem one_le_yulePopulation {ω : ℕ → ℝ} {u : ℝ} (hu : 0 ≤ u)
    (hω : Tendsto (RealWalk.partialSum ω) atTop atTop) :
    1 ≤ yulePopulation ω u := by
  have hex : {j | u < RealWalk.partialSum ω j}.Nonempty := by
    obtain ⟨j, hj⟩ := (hω.eventually_gt_atTop u).exists
    exact ⟨j, hj⟩
  have hj : u < RealWalk.partialSum ω (yulePopulation ω u) := Nat.sInf_mem hex
  by_contra h
  have hz : yulePopulation ω u = 0 := by omega
  rw [hz, show RealWalk.partialSum ω 0 = 0 by simp [RealWalk.partialSum]] at hj
  exact (not_lt_of_ge hu) hj

/-- On the original Yule source, inverse reconstruction from transformed births is the original
population, provided the terminal value is positive. -/
private theorem inverseBirthPath_transformed (lam : ℝ) (hlam : 0 < lam)
    (ω : ℕ → ℝ) {e : ℝ} (he : 0 < e) :
    inverseBirthPath lam (e, fun n => e * (Real.exp (lam *
      RealWalk.partialSum ω n) - 1)) = (fun t : ℝ≥0 => yulePopulation ω (t : ℝ)) := by
  let F : ℝ → ℝ := fun u => e * (Real.exp (lam * u) - 1)
  have hF : StrictMono F := fun a b hab =>
    mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hlam)) _) he
  funext t
  apply congrArg sInf
  ext n
  exact hF.lt_iff_lt


/-- The Yule and Poisson sources have the same terminal/birth joint law. -/
private theorem terminal_birth_source_eq (lam : ℝ) (hlam : 0 < lam) :
    (yuleHoldingLaw lam).map (fun ω => (yuleTerminalValue lam ω,
      fun n => yuleTerminalValue lam ω *
        (Real.exp (lam * RealWalk.partialSum ω n) - 1))) =
      (((RealWalk.iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
        ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).prod (expMeasure 1)).map
        (fun z => (z.2, RealWalk.partialSum z.1)) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  rw [terminal_birth_map lam hlam, source_birth_map]

/-- Inverse reconstruction on the independent Poisson source has the sampled exponential as its
terminal limit. -/
private theorem ae_tendsto_inverseBirthPath_terminal (lam : ℝ) (hlam : 0 < lam) :
    ∀ᵐ z ∂(((RealWalk.iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
      ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).prod (expMeasure 1)),
      Filter.Tendsto (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) *
        ((inverseBirthPath lam (z.2, RealWalk.partialSum z.1)) t : ℝ))
        Filter.atTop (nhds z.2) := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure one_pos
  let w : (ℕ → ℝ) × ℝ → (ℕ → ℝ) := fun z =>
    KendallConditionalPoisson.prepend z.2 z.1
  have hw : Measurable w := KendallConditionalPoisson.measurable_prepend.comp
    (measurable_snd.prodMk measurable_fst)
  have hwlaw : (((RealWalk.iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
      ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).prod (expMeasure 1)).map w =
      KendallConditionalPoisson.iidExp := by
    calc
      _ = ((((RealWalk.iidLaw ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
          ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ)).prod (expMeasure 1)).map
          Prod.swap).map (fun q : ℝ × (ℕ → ℝ) =>
            KendallConditionalPoisson.prepend q.1 q.2) := by
        rw [Measure.map_map KendallConditionalPoisson.measurable_prepend measurable_swap]
        rfl
      _ = ((expMeasure 1).prod ((RealWalk.iidLaw
          ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩ :
          ProbabilityMeasure (ℕ → ℝ)) : Measure (ℕ → ℝ))).map
          (fun q : ℝ × (ℕ → ℝ) => KendallConditionalPoisson.prepend q.1 q.2) := by
        rw [Measure.prod_swap]
      _ = KendallConditionalPoisson.iidExp :=
        KendallConditionalPoisson.prepend_map
  have hmap : MeasurePreserving w _ KendallConditionalPoisson.iidExp := ⟨hw, hwlaw⟩
  have hy : ∀ᵐ z ∂KendallConditionalPoisson.iidExp, Filter.Tendsto
      (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) *
        (yulePopulation (KendallConditionalPoisson.logGap lam z) (t : ℝ) : ℝ))
      Filter.atTop (nhds (yuleTerminalValue lam
        (KendallConditionalPoisson.logGap lam z))) := by
    apply ae_of_ae_map (μ := KendallConditionalPoisson.iidExp)
      (p := fun ω => Filter.Tendsto
        (fun t : ℝ≥0 => Real.exp (-lam * (t : ℝ)) * (yulePopulation ω (t : ℝ) : ℝ))
        Filter.atTop (nhds (yuleTerminalValue lam ω)))
      (KendallConditionalPoisson.measurable_logGap lam).aemeasurable
    rw [KendallConditionalPoisson.logGap_map lam hlam]
    filter_upwards [ae_tendsto_yulePopulation_terminalValue lam hlam] with ω hω
    have hreal := hω.comp (NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id)
    simpa only [Function.comp_def, id_eq, neg_mul] using hreal
  filter_upwards [hmap.quasiMeasurePreserving.ae hy,
    hmap.quasiMeasurePreserving.ae (KendallConditionalPoisson.iidExp_terminal lam hlam),
    hmap.quasiMeasurePreserving.ae
      (KendallConditionalPoisson.transformedBirth_on_logGap lam hlam),
    hmap.quasiMeasurePreserving.ae KendallConditionalPoisson.iidExp_ae_pos]
    with z hyz hz hB hpos
  have hshift : RealWalk.shift 1 (w z) = z.1 := by
    funext i
    change KendallConditionalPoisson.prepend z.2 z.1 (1 + i) = z.1 i
    rw [Nat.add_comm]
    rfl
  have he : 0 < yuleTerminalValue lam (KendallConditionalPoisson.logGap lam (w z)) := by
    rw [hz]
    exact hpos 0
  have hpath := inverseBirthPath_transformed lam hlam
    (KendallConditionalPoisson.logGap lam (w z)) he
  unfold KendallConditionalPoisson.transformedBirth at hB
  rw [hz] at hB
  rw [hz, hB, hshift] at hpath
  change inverseBirthPath lam (z.2, RealWalk.partialSum z.1) =
      (fun t : ℝ≥0 => yulePopulation (KendallConditionalPoisson.logGap lam (w z)) t)
    at hpath
  rw [hpath]
  rw [hz] at hyz
  exact hyz

/-- Weak crossing in an original birth sequence. -/
private noncomputable def weakPopulation (π : ℕ → ℝ) (t : ℝ) : ℕ :=
  sInf {n : ℕ | t ≤ RealWalk.partialSum π n}

/-- The first `N` gaps in reverse order, followed by unit dummy gaps. -/
private def reverseGaps (π : ℕ → ℝ) (N i : ℕ) : ℝ :=
  if i < N then π (N - 1 - i) else 1


/-- The successor formula for birth times. -/
private theorem partialSum_succ (π : ℕ → ℝ) (n : ℕ) :
    RealWalk.partialSum π (n + 1) = RealWalk.partialSum π n + π n := by
  simp only [RealWalk.partialSum, Finset.sum_range_succ]

/-- Strictly increasing partial sums have positive gaps. -/
private theorem gaps_pos_of_strictMono {π : ℕ → ℝ}
    (hπ : StrictMono (RealWalk.partialSum π)) (i : ℕ) : 0 < π i := by
  have h := hπ (Nat.lt_succ_self i)
  rw [partialSum_succ] at h
  linarith

/-- Reversed partial sums telescope against the original birth times. -/
private theorem reversePartialSum (π : ℕ → ℝ) (N n : ℕ) (hn : n ≤ N) :
    RealWalk.partialSum (reverseGaps π N) n =
      RealWalk.partialSum π N - RealWalk.partialSum π (N - n) := by
  induction n with
  | zero => simp [RealWalk.partialSum]
  | succ n ih =>
      have hsum : RealWalk.partialSum π (N - n) =
          RealWalk.partialSum π (N - (n + 1)) + π (N - 1 - n) := by
        rw [show N - n = N - (n + 1) + 1 by omega, partialSum_succ]
        rw [show N - 1 - n = N - (n + 1) by omega]
      have ihn := ih (by omega)
      rw [partialSum_succ]
      rw [reverseGaps, ite_eq_left (by omega)]
      linarith

/-- Weak crossing at `J_N-t` is the pure-death count associated with reversed gaps. -/
private theorem weakPopulation_reverse {π : ℕ → ℝ}
    (hπ : StrictMono (RealWalk.partialSum π)) (N : ℕ) (t : ℝ≥0) :
    weakPopulation π (RealWalk.partialSum π N - (t : ℝ)) =
      N + 1 - yulePopulation (reverseGaps π N) t := by
  let J := RealWalk.partialSum π
  let J' := RealWalk.partialSum (reverseGaps π N)
  have hJ0 : J 0 = 0 := by simp [J, RealWalk.partialSum]
  have hgap : ∀ i, 0 ≤ reverseGaps π N i := by
    intro i
    rw [reverseGaps]
    split_ifs
    · exact (gaps_pos_of_strictMono hπ _).le
    · exact zero_le_one
  have hmono : Monotone J' := monotone_partialSum hgap
  by_cases ht : J N ≤ (t : ℝ)
  · have hweak : weakPopulation π (J N - (t : ℝ)) = 0 := by
      apply Nat.sInf_eq_zero.mpr
      exact Or.inl (by simpa [J, RealWalk.partialSum] using sub_nonpos.mpr ht)
    have hN : J' N = J N := by
      change RealWalk.partialSum (reverseGaps π N) N = J N
      rw [reversePartialSum π N N le_rfl]
      change J N - J (N - N) = J N
      simp only [Nat.sub_self, hJ0, sub_zero]
    have htail (m : ℕ) : J' (N + m) = J N + (m : ℝ) := by
      induction m with
      | zero => simpa using hN
      | succ m ih =>
          rw [show N + (m + 1) = N + m + 1 by omega]
          change RealWalk.partialSum (reverseGaps π N) (N + m + 1) = J N + (m + 1 : ℕ)
          rw [partialSum_succ]
          change J' (N + m) + reverseGaps π N (N + m) = J N + (m + 1 : ℕ)
          rw [ih, reverseGaps, ite_eq_right (by omega)]
          push_cast
          ring
    have hbound (n : ℕ) (hn : n ≤ N) : J' n ≤ (t : ℝ) := by
      change RealWalk.partialSum (reverseGaps π N) n ≤ (t : ℝ)
      rw [reversePartialSum π N n hn]
      change J N - J (N - n) ≤ (t : ℝ)
      have hjnonneg : 0 ≤ J (N - n) := by
        rw [← hJ0]
        exact hπ.monotone (Nat.zero_le _)
      linarith
    have hY : N + 1 ≤ yulePopulation (reverseGaps π N) t := by
      by_contra hnot
      have hlt : yulePopulation (reverseGaps π N) t < N + 1 := Nat.lt_of_not_ge hnot
      obtain ⟨m, hm⟩ := exists_nat_ge ((t : ℝ) - J N)
      have hmem := Nat.sInf_mem (show {n : ℕ | (t : ℝ) < J' n}.Nonempty from
        ⟨N + (m + 1), by
          change (t : ℝ) < J' (N + (m + 1))
          rw [htail]
          push_cast
          linarith⟩)
      exact (not_lt_of_ge (hbound _ (Nat.le_of_lt_succ hlt))) hmem
    rw [hweak]
    exact (Nat.sub_eq_zero_of_le hY).symm
  · have htlt : (t : ℝ) < J N := lt_of_not_ge ht
    let D := weakPopulation π (J N - (t : ℝ))
    have hne : {n : ℕ | J N - (t : ℝ) ≤ J n}.Nonempty := ⟨N, sub_le_self _ t.2⟩
    have hDmem : J N - (t : ℝ) ≤ J D := Nat.sInf_mem hne
    have hDle : D ≤ N := Nat.sInf_le (sub_le_self _ t.2)
    have hDpos : 0 < D := by
      by_contra hnot
      have hD0 : D = 0 := by omega
      rw [hD0, show J 0 = 0 by simp [J, RealWalk.partialSum]] at hDmem
      linarith
    have hprev : J (D - 1) < J N - (t : ℝ) := by
      exact lt_of_not_ge (Nat.notMem_of_lt_sInf (show D - 1 < D by omega))
    have hY : yulePopulation (reverseGaps π N) t = N - D + 1 := by
      apply (yulePopulation_eq_iff hmono (by omega)).2
      constructor
      · rw [show N - D + 1 - 1 = N - D by omega,
          reversePartialSum π (N := N) (N - D) (by omega),
          show N - (N - D) = D by omega]
        linarith
      · rw [reversePartialSum π (N := N) (N - D + 1) (by omega),
          show N - (N - D + 1) = D - 1 by omega]
        linarith
    rw [hY]
    change D = N + 1 - (N - D + 1)
    omega

/-- Reversed transformed births reduce to weak crossing at `J_N-t`. -/
private theorem reversedBirthPath_transformed (lam : ℝ) (hlam : 0 < lam)
    (π : ℕ → ℝ) (hπ : StrictMono (RealWalk.partialSum π)) {e : ℝ} (he : 0 < e)
    (N : ℕ) :
    reversedBirthPath lam N (e, fun n => e * (Real.exp (lam *
      RealWalk.partialSum π n) - 1)) =
      (fun t : ℝ≥0 => weakPopulation π (RealWalk.partialSum π N - (t : ℝ))) := by
  let F : ℝ → ℝ := fun u => e * (Real.exp (lam * u) - 1)
  have hF : StrictMono F := fun a b hab =>
    mul_lt_mul_of_pos_left
      (sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hlam)) _) he
  have hJ0 : 0 ≤ RealWalk.partialSum π N := by
    have h := hπ.monotone (Nat.zero_le N)
    simpa [RealWalk.partialSum] using h
  have hB : 0 ≤ e * (Real.exp (lam * RealWalk.partialSum π N) - 1) := by
    exact mul_nonneg he.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hlam.le hJ0)))
  have hclock : kendallTime lam e (e * (Real.exp (lam *
      RealWalk.partialSum π N) - 1)) = RealWalk.partialSum π N := by
    apply hF.injective
    exact kendallTime_exp lam e _ hlam he hB
  funext t
  simp only [reversedBirthPath, hclock, weakPopulation]
  apply congrArg sInf
  ext n
  exact hF.le_iff_le

/-- Exponential-one gaps are almost surely positive and nonexplosive. -/
private theorem ae_exp_goodGaps :
    ∀ᵐ π ∂KendallConditionalPoisson.iidExp,
      (∀ i, 0 < π i) ∧ Tendsto (RealWalk.partialSum π) atTop atTop := by
  have hnot : ¬ Summable (fun _ : ℕ => (1 : ℝ)⁻¹) := by
    intro h
    have h' := h.tendsto_atTop_zero
    simp only [inv_one] at h'
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h')
  filter_upwards [KendallConditionalPoisson.iidExp_ae_pos,
    ae_tendsto_sum_atTop_of_iIndepFun_exponential KendallConditionalPoisson.iidExp
      (fun i z => z i) (fun _ => 1) measurable_pi_apply
      KendallConditionalPoisson.iidExp_indep
      KendallConditionalPoisson.iidExp_map_eval (fun _ => one_pos) hnot] with π hπ hsum
  exact ⟨hπ, hsum⟩

/-- Positive nonexplosive gaps identify a Yule count fiber with its arrival interval. -/
private theorem yulePopulation_arrival_fiber {π : ℕ → ℝ}
    (hπ : (∀ i, 0 < π i) ∧ Tendsto (RealWalk.partialSum π) atTop atTop)
    (t : ℝ) (q : ℕ) :
    yulePopulation π t = q + 1 ↔
      RealWalk.partialSum π q ≤ t ∧ t < RealWalk.partialSum π (q + 1) := by
  simpa using (yulePopulation_eq_iff (k := q + 1)
    (strictMono_partialSum hπ.1).monotone (by omega))

/-- The exponential arrival-cylinder formula in terms of the Yule population fibers. -/
private theorem exp_yule_arrivalCylinder {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℕ)
    (htpos : ∀ i, 0 < t i) (ht : StrictMono t) (hq : Monotone q) :
    KendallConditionalPoisson.iidExp
        {π | ∀ i, yulePopulation π (t i) = q i + 1} =
      ∏ i : Fin k,
        poissonMeasure
          (t i - (if hi : i.val = 0 then 0 else t ⟨i.val - 1, by omega⟩)).toNNReal
          {q i - (if hi : i.val = 0 then 0 else q ⟨i.val - 1, by omega⟩)} := by
  have heq : {π | ∀ i, yulePopulation π (t i) = q i + 1} =ᵐ[
      KendallConditionalPoisson.iidExp]
      (fun z => RealWalk.partialSum z) ⁻¹'
        KendallConditionalPoisson.arrivalCylinder t q := by
    filter_upwards [ae_exp_goodGaps] with π hπ
    apply propext
    apply forall_congr'
    intro i
    exact yulePopulation_arrival_fiber hπ (t i) (q i)
  rw [measure_congr heq]
  exact KendallConditionalPoisson.exp_arrivalCylinder t q htpos ht hq

end BGW.RandomGrowth.KendallEmbedding
