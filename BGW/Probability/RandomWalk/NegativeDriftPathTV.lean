/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.RandomWalk.NegativeDriftHittingTail
import BGW.Probability.RandomWalk.FirstPassageSubexponential
import BGW.Probability.RandomWalk.NegativeDriftPathAux
import BGW.Probability.RandomWalk.NegativeDriftHittingTailAux
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.WithDensity
import BGW.Probability.TotalVariation.Bounds
import BGW.Probability.TotalVariation.Discrete
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Pareto

/-!
# Whole-path total variation for negative-drift walks

The increment space is the full product `ℕ → ℤ`, with its product sigma-algebra. The walk
starts at `walkPath ω 0 = 0`. Conditioning on `prefixEvent n` uses the same prefix event as
`BGW.Probability.RandomWalk.NegativeDriftHittingTail`. A one-big-jump component with index `k ≥ 0`
has physical jump time `k + 1` and weight `survivalTail ν (k + 1) / expectedHittingTime ν`.
Its first `k` increments are conditioned on survival through time `k`, its closed-tail jump is at
coordinate `k`, and its suffix is iid. Null conditioning and a nonsummable mixing tail give the
Dirac law of the zero increment path; summability implies `1 ≤ expectedHittingTime ν`, and
infinite mass is never interpreted as a probability.

The good event requires nonnegativity through time `n` and exactly one of the first `n` increments
above the closed threshold `γ * n`. Total variation is Mathlib's full `L¹` distance, without a
factor of one half.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal BigOperators
open BGW.Analysis.RegularVariation
open BGW.Probability.TotalVariation

namespace BGW.Probability.RandomWalk

/-- The independent product step law, packaged as a probability measure. -/
noncomputable def iidStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    ProbabilityMeasure (ℕ → ℤ) :=
  ⟨Measure.infinitePi fun _ : ℕ => ν, inferInstance⟩

/-- The underlying measure of `iidStepLaw` is the independent product. -/
@[simp] theorem iidStepLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν] :
    (iidStepLaw ν).toMeasure = Measure.infinitePi fun _ : ℕ => ν := by
  rfl

open Classical in
/-- The whole increment law conditioned on survival, with zero-path Dirac fallback. -/
noncomputable def conditionedPathLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (n : ℕ) : ProbabilityMeasure (ℕ → ℤ) :=
  if h : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) ≠ 0 then
    ⟨(Measure.infinitePi fun _ : ℕ => ν)[|prefixEvent n],
      cond_isProbabilityMeasure h⟩
  else diracProba 0

/-- On a nonnull survival event, the conditioned law is ordinary measure conditioning. -/
theorem conditionedPathLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n : ℕ} (h : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) ≠ 0) :
    (conditionedPathLaw ν n).toMeasure =
      (Measure.infinitePi fun _ : ℕ => ν)[|prefixEvent n] := by
  classical
  simp [conditionedPathLaw, h]

/-- On a null survival event, conditioning falls back to the zero increment path. -/
theorem conditionedPathLaw_eq_dirac (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {n : ℕ} (h : (Measure.infinitePi fun _ : ℕ => ν) (prefixEvent n) = 0) :
    (conditionedPathLaw ν n).toMeasure = Measure.dirac 0 := by
  classical
  simp [conditionedPathLaw, h, diracProba]

open Classical in
/-- A step conditioned to lie above the closed real threshold, with zero-step fallback. -/
noncomputable def tailStepLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (x : ℝ) : ProbabilityMeasure ℤ :=
  if h : ν {z : ℤ | x ≤ (z : ℝ)} ≠ 0 then
    ⟨ν[|{z : ℤ | x ≤ (z : ℝ)}], cond_isProbabilityMeasure h⟩
  else diracProba 0

/-- On a nonnull closed tail, `tailStepLaw` is ordinary conditioning. -/
theorem tailStepLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {x : ℝ} (h : ν {z : ℤ | x ≤ (z : ℝ)} ≠ 0) :
    (tailStepLaw ν x).toMeasure = ν[|{z : ℤ | x ≤ (z : ℝ)}] := by
  classical
  simp [tailStepLaw, h]

/-- Splice a prefix of length `k`, a jump at coordinate `k`, and an infinite suffix. -/
def spliceIncrements (k : ℕ) (a : ℕ → ℤ) (x : ℤ) (b : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i < k then a i else if i = k then x else b (i - k - 1)

/-- Coordinates strictly before the splice point come from the prefix. -/
theorem spliceIncrements_apply_of_lt {k i : ℕ} (h : i < k)
    (a : ℕ → ℤ) (x : ℤ) (b : ℕ → ℤ) :
    spliceIncrements k a x b i = a i := by
  simp [spliceIncrements, h]

/-- The coordinate at the splice point is the inserted jump. -/
@[simp] theorem spliceIncrements_apply_self (k : ℕ) (a : ℕ → ℤ) (x : ℤ)
    (b : ℕ → ℤ) :
    spliceIncrements k a x b k = x := by
  simp [spliceIncrements]

/-- Coordinates after the splice point come from the shifted suffix. -/
@[simp] theorem spliceIncrements_apply_add (k i : ℕ) (a : ℕ → ℤ) (x : ℤ)
    (b : ℕ → ℤ) :
    spliceIncrements k a x b (k + i + 1) = b i := by
  simp only [spliceIncrements]
  simp [show ¬k + i + 1 < k by omega, show k + i + 1 ≠ k by omega]
  congr 1
  omega

/-- Splicing is measurable in the product of its prefix, jump, and suffix inputs. -/
theorem measurable_spliceIncrements (k : ℕ) :
    Measurable (fun q : (ℕ → ℤ) × ℤ × (ℕ → ℤ) =>
      spliceIncrements k q.1 q.2.1 q.2.2) := by
  apply Measurable.of_eval
  intro i
  simp only [spliceIncrements]
  split_ifs <;> fun_prop

/-- At physical jump time `k + 1`, independently sample a conditioned prefix, tail jump, and
suffix; the first `k` increments survive through time `k` and the jump is at coordinate `k`. -/
noncomputable def oneBigJumpAtLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n k : ℕ) : ProbabilityMeasure (ℕ → ℤ) :=
  ((conditionedPathLaw ν (k + 1)).prod
    ((tailStepLaw ν (γ * (n : ℝ))).prod (iidStepLaw ν))).map
      (fun q => spliceIncrements k q.1 q.2.1 q.2.2)

/-- The one-big-jump component is the pushforward of the explicit independent triple. -/
theorem oneBigJumpAtLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n k : ℕ) :
    (oneBigJumpAtLaw ν γ n k).toMeasure =
      ((conditionedPathLaw ν (k + 1)).toMeasure.prod
        ((tailStepLaw ν (γ * (n : ℝ))).toMeasure.prod (iidStepLaw ν).toMeasure)).map
          (fun q => spliceIncrements k q.1 q.2.1 q.2.2) := by
  rfl

/-- The raw normalized mixture over physical jump times `k + 1`, before probability packaging. -/
private noncomputable def oneBigJumpPathMixture (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) : Measure (ℕ → ℤ) :=
  Measure.sum fun k : ℕ =>
    ENNReal.ofReal (survivalTail ν (k + 1) / expectedHittingTime ν) •
      (oneBigJumpAtLaw ν γ n k).toMeasure

/-- Under summability, the raw mixture is a probability; its denominator is at least one. -/
private theorem isProbabilityMeasure_oneBigJumpPathMixture
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (γ : ℝ) (n : ℕ)
    (hs : Summable (fun k : ℕ => survivalTail ν (k + 1))) :
    IsProbabilityMeasure (oneBigJumpPathMixture ν γ n) := by
  have hE : 0 < expectedHittingTime ν :=
    zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have hnonneg (k : ℕ) : 0 ≤ survivalTail ν (k + 1) / expectedHittingTime ν :=
    div_nonneg ENNReal.toReal_nonneg hE.le
  refine ⟨?_⟩
  rw [oneBigJumpPathMixture, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (hs.div_const _)]
  have hsum : (∑' k : ℕ, survivalTail ν (k + 1) / expectedHittingTime ν) = 1 := by
    rw [tsum_div_const, ← expectedHittingTime, div_self hE.ne']
  rw [hsum]
  norm_num

open Classical in
/-- The normalized one-big-jump whole-path law, with zero-path Dirac fallback. -/
@[no_expose]
noncomputable def oneBigJumpPathLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) : ProbabilityMeasure (ℕ → ℤ) :=
  if h : Summable (fun k : ℕ => survivalTail ν (k + 1)) then
    ⟨oneBigJumpPathMixture ν γ n, isProbabilityMeasure_oneBigJumpPathMixture ν γ n h⟩
  else diracProba 0

/-- With a summable mixing tail, the one-big-jump law is the displayed normalized countable sum. -/
theorem oneBigJumpPathLaw_toMeasure (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) (hs : Summable (fun k : ℕ => survivalTail ν (k + 1))) :
    (oneBigJumpPathLaw ν γ n).toMeasure = Measure.sum fun k : ℕ =>
      ENNReal.ofReal (survivalTail ν (k + 1) / expectedHittingTime ν) •
        (oneBigJumpAtLaw ν γ n k).toMeasure := by
  classical
  simp [oneBigJumpPathLaw, hs, oneBigJumpPathMixture]

/-- A nonsummable mixing tail falls back to the zero increment path. -/
theorem oneBigJumpPathLaw_eq_dirac (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (γ : ℝ) (n : ℕ) (h : ¬Summable (fun k : ℕ => survivalTail ν (k + 1))) :
    (oneBigJumpPathLaw ν γ n).toMeasure = Measure.dirac 0 := by
  classical
  simp [oneBigJumpPathLaw, h, diracProba]

/-- Nonnegative paths through time `n` having exactly one large increment among the first `n`.
The increment at index `i` is step `i + 1`. -/
def oneLargeJumpGoodEvent (γ : ℝ) (n : ℕ) : Set (ℕ → ℤ) :=
  {ω | ω ∈ prefixEvent (n + 1) ∧
    ∃! k : ℕ, k < n ∧ γ * (n : ℝ) ≤ (ω k : ℝ)}

/-- The one-large-jump good event is measurable on the whole product path space. -/
theorem measurableSet_oneLargeJumpGoodEvent (γ : ℝ) (n : ℕ) :
    MeasurableSet (oneLargeJumpGoodEvent γ n) := by
  let L : ℕ → Set (ℕ → ℤ) := fun k => {ω | γ * (n : ℝ) ≤ (ω k : ℝ)}
  have hL (k : ℕ) : MeasurableSet (L k) := measurableSet_le measurable_const (by fun_prop)
  have hunique : MeasurableSet {ω : ℕ → ℤ |
      ∃! k : ℕ, k < n ∧ γ * (n : ℝ) ≤ (ω k : ℝ)} := by
    have heq : {ω : ℕ → ℤ | ∃! k : ℕ, k < n ∧ γ * (n : ℝ) ≤ (ω k : ℝ)} =
        ⋃ k ∈ Finset.range n, L k ∩ ⋂ l ∈ Finset.range n, (L l)ᶜ ∪ {ω | l = k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ExistsUnique, Set.mem_iUnion, Finset.mem_range,
        Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Set.mem_union, L]
      constructor
      · rintro ⟨w, ⟨hw, hPw⟩, huniq⟩
        refine ⟨w, hw, hPw, fun l hl => ?_⟩
        by_cases hPl : γ * (n : ℝ) ≤ (ω l : ℝ)
        · exact Or.inr (huniq l ⟨hl, hPl⟩)
        · exact Or.inl hPl
      · rintro ⟨w, hw, hPw, huniq⟩
        refine ⟨w, ⟨hw, hPw⟩, fun l hl => ?_⟩
        rcases huniq l hl.1 with hnl | hlw
        · exact (hnl hl.2).elim
        · exact hlw
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun k _ => (hL k).inter <|
      Finset.measurableSet_biInter _ fun l _ =>
        (hL l).compl.union (by by_cases h : l = k <;> simp [h])
  exact (measurableSet_prefixEvent (n + 1)).inter hunique

/-- Membership exposes both the nonnegative prefix and the unique large-jump witness. -/
theorem mem_oneLargeJumpGoodEvent {ω : ℕ → ℤ} {γ : ℝ} {n : ℕ} :
    ω ∈ oneLargeJumpGoodEvent γ n ↔ (∀ k ≤ n, 0 ≤ walkPath ω k) ∧
      ∃! k : ℕ, k < n ∧ γ * (n : ℝ) ≤ (ω k : ℝ) := by
  simp [oneLargeJumpGoodEvent, prefixEvent]

/-- The whole position path is a measurable map of the increment path. -/
theorem measurable_walkPath_fun : Measurable (walkPath : (ℕ → ℤ) → ℕ → ℤ) :=
  Measurable.of_eval measurable_walkPath


/-- The positions through the end of the prefix retain the original walk. -/
theorem walkPath_splice_before (k m : ℕ) (a b : ℕ → ℤ) (x : ℤ) (hm : m ≤ k) :
    walkPath (spliceIncrements k a x b) m = walkPath a m := by
  apply Finset.sum_congr rfl
  intro i hi
  exact spliceIncrements_apply_of_lt ((Finset.mem_range.mp hi).trans_le hm) a x b

/-- After the jump, positions are the post-jump height plus the suffix walk. -/
theorem walkPath_splice_after (k m : ℕ) (a b : ℕ → ℤ) (x : ℤ) :
    walkPath (spliceIncrements k a x b) (k + 1 + m) =
      walkPath a k + x + walkPath b m := by
  induction m with
  | zero =>
    simp [walkPath_zero, walkPath_succ, walkPath_splice_before]
  | succ m ih =>
    rw [show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega, walkPath_succ, ih,
      show k + 1 + m = k + m + 1 by omega, spliceIncrements_apply_add,
      walkPath_succ, add_assoc]


private theorem tendsto_measureReal_univ_of_ae_eventually
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ A n) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 1) := by
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure
    (μ := μ) (L := atTop) MeasurableSet.univ hA (by simpa only [mem_univ, iff_true] using h)
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp ht

/-- The conditional mass of a higher closed threshold is the ratio of the two tails. -/
theorem cond_real_tail_ratio (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {x y : ℝ} (hx : ν {z : ℤ | x ≤ (z : ℝ)} ≠ 0) (hxy : x ≤ y) :
    (tailStepLaw ν x).toMeasure.real {z : ℤ | y ≤ (z : ℝ)} =
      rightTail ν y / rightTail ν x := by
  rw [tailStepLaw_toMeasure ν hx, measureReal_def, cond_apply' MeasurableSet.of_discrete]
  have he : {z : ℤ | x ≤ (z : ℝ)} ∩ {z : ℤ | y ≤ (z : ℝ)} =
      {z : ℤ | y ≤ (z : ℝ)} := Set.inter_eq_right.mpr (fun _ hz => hxy.trans hz)
  rw [he, ENNReal.toReal_mul, ENNReal.toReal_inv, rightTail, rightTail, measureReal_def,
    measureReal_def, div_eq_inv_mul]

private theorem tendsto_measureReal_inter
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hA_lim : Tendsto (fun n => μ.real (A n)) atTop (𝓝 1))
    (hB_lim : Tendsto (fun n => μ.real (B n)) atTop (𝓝 1)) :
    Tendsto (fun n => μ.real (A n ∩ B n)) atTop (𝓝 1) := by
  have hAc : Tendsto (fun n => μ.real (A n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hA_lim
    simpa only [measureReal_compl (hA _), probReal_univ, sub_self] using h
  have hBc : Tendsto (fun n => μ.real (B n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hB_lim
    simpa only [measureReal_compl (hB _), probReal_univ, sub_self] using h
  have hLower := (tendsto_const_nhds (x := (1 : ℝ))).sub (hAc.add hBc)
  simp only [add_zero, sub_zero] at hLower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLower tendsto_const_nhds
    (fun n => ?_) (fun _ => measureReal_le_one)
  calc
    1 - (μ.real (A n)ᶜ + μ.real (B n)ᶜ) ≤ 1 - μ.real ((A n)ᶜ ∪ (B n)ᶜ) :=
      sub_le_sub_left (measureReal_union_le _ _) _
    _ = μ.real (A n ∩ B n) := by
      rw [← compl_inter, measureReal_compl ((hA n).inter (hB n)), probReal_univ]
      ring

private theorem tendsto_iidStepLaw_noLargeJump
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => (iidStepLaw ν).toMeasure.real
      {b | ∀ i < n, (b i : ℝ) < γ * (n : ℝ)}) atTop (𝓝 1) := by
  let Q := (iidStepLaw ν).toMeasure
  let E (n : ℕ) : Set (ℕ → ℤ) := ⋃ i ∈ Finset.range n, {b | γ * (n : ℝ) ≤ (b i : ℝ)}
  have hE (n : ℕ) : MeasurableSet (E n) :=
    Finset.measurableSet_biUnion _ fun _ _ => measurableSet_le measurable_const (by fun_prop)
  have heval (n i : ℕ) : Q.real {b | γ * (n : ℝ) ≤ (b i : ℝ)} =
      rightTail ν (γ * (n : ℝ)) := by
    change (Measure.infinitePi fun _ : ℕ => ν).real _ = _
    have hmap : (Measure.infinitePi fun _ : ℕ => ν).map (fun b => b i) = ν :=
      Measure.infinitePi_map_eval _ i
    calc
      _ = ((Measure.infinitePi fun _ : ℕ => ν).map (fun b => b i)).real
          {z : ℤ | γ * (n : ℝ) ≤ (z : ℝ)} := by
        rw [map_measureReal_apply (measurable_pi_apply i) MeasurableSet.of_discrete]
        rfl
      _ = _ := by rw [hmap]; rfl
  have hbound (n : ℕ) : Q.real (E n) ≤ (n : ℝ) * rightTail ν (γ * (n : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, Q.real {b | γ * (n : ℝ) ≤ (b i : ℝ)} :=
        measureReal_biUnion_finset_le _ _
      _ = _ := by simp only [heval, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hE0 : Tendsto (fun n => Q.real (E n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg) hbound
      (tendsto_natCast_mul_rightTail ν hβ hγ hreg)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hE0
  simp only [sub_zero] at hlim
  apply hlim.congr
  intro n
  have hD : {b | ∀ i < n, (b i : ℝ) < γ * (n : ℝ)} = (E n)ᶜ := by
    ext b
    simp [E, not_le]
  rw [hD, measureReal_compl (hE n), probReal_univ]

private theorem eventually_suffix_controls {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {b : ℕ → ℤ}
    (hb : Tendsto (fun i : ℕ => (walkPath b i : ℝ) / (i : ℝ)) atTop (𝓝 (-γ))) :
    ∀ᶠ n : ℕ in atTop, (∀ i ≤ n, -(γ + δ) * n ≤ (walkPath b i : ℝ)) ∧
      ∀ i < n, (b i : ℝ) < γ * n := by
  let ε := min (δ / 2) (γ / 4)
  have heps : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : 2 * ε ≤ δ := by have := min_le_left (δ / 2) (γ / 4); linarith
  have hεγ : 4 * ε ≤ γ := by have := min_le_right (δ / 2) (γ / 4); linarith
  obtain ⟨C, _, hC⟩ := walk_error_bound heps hb
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop heps).eventually_gt_atTop C]
      with n hn
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have hi' : (i : ℝ) ≤ n := by exact_mod_cast hi
    have h1 := mul_le_mul_of_nonneg_left hi' heps.le
    have h2 := mul_le_mul_of_nonneg_left hi' hγ.le
    have h3 := mul_le_mul_of_nonneg_right hεδ (Nat.cast_nonneg n)
    linarith [(abs_le.mp (hC i)).1]
  · have hi' : ((i + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    have hi'' : (i : ℝ) ≤ n := by exact_mod_cast hi.le
    have h1 := mul_le_mul_of_nonneg_left hi' heps.le
    have h2 := mul_le_mul_of_nonneg_left hi'' heps.le
    have h3 := mul_le_mul_of_nonneg_right hεγ (Nat.cast_nonneg n)
    have h4 := (abs_le.mp (hC (i + 1))).2
    have h5 := (abs_le.mp (hC i)).1
    push_cast [walkPath_succ] at h4
    linarith

private theorem splice_mem_goodEvent {γ δ : ℝ} {n k : ℕ} (hk : k < n)
    (hδ : 0 ≤ δ) {a b : ℕ → ℤ} {x : ℤ} (ha : a ∈ prefixEvent (k + 1))
    (ha' : ∀ i < k, (a i : ℝ) < γ * n) (hx : (γ + δ) * n ≤ (x : ℝ))
    (hb : ∀ i ≤ n, -(γ + δ) * n ≤ (walkPath b i : ℝ))
    (hb' : ∀ i < n, (b i : ℝ) < γ * n) :
    spliceIncrements k a x b ∈ oneLargeJumpGoodEvent γ n := by
  rw [mem_oneLargeJumpGoodEvent]
  refine ⟨fun i hi => ?_, ⟨k, ⟨hk, ?_⟩, fun j hj => ?_⟩⟩
  · by_cases hik : i ≤ k
    · rw [walkPath_splice_before k i a b x hik]
      exact ha i (Nat.lt_succ_of_le hik)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ i by omega)
      rw [walkPath_splice_after]
      have h0 : 0 ≤ (walkPath a k : ℝ) := by exact_mod_cast ha k (Nat.lt_succ_self k)
      have h1 := hb j (by omega)
      exact_mod_cast (show 0 ≤ (walkPath a k : ℝ) + (x : ℝ) + (walkPath b j : ℝ) by
        linarith)
  · rw [spliceIncrements_apply_self]
    exact (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans hx
  · rcases lt_trichotomy j k with h | h | h
    · exact ((ha' j h).not_ge (by simpa [spliceIncrements_apply_of_lt h] using hj.2)).elim
    · exact h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ j by omega)
      have he : k + 1 + l = k + l + 1 := by omega
      rw [he, spliceIncrements_apply_add] at hj
      exact ((hb' l (by omega)).not_ge hj.2).elim

private theorem tendsto_oneBigJumpAtLaw_goodEvent
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      (oneBigJumpAtLaw ν γ n k).toMeasure.real (oneLargeJumpGoodEvent γ n))
      atTop (𝓝 1) := by
  let P := (conditionedPathLaw ν (k + 1)).toMeasure
  let Q := (iidStepLaw ν).toMeasure
  let A (n : ℕ) : Set (ℕ → ℤ) :=
    prefixEvent (k + 1) ∩ {a | ∀ i < k, (a i : ℝ) < γ * n}
  have hA (n : ℕ) : MeasurableSet (A n) := by
    have he : {a : ℕ → ℤ | ∀ i < k, (a i : ℝ) < γ * n} =
        ⋂ i ∈ Finset.range k, {a | (a i : ℝ) < γ * n} := by ext; simp
    exact (measurableSet_prefixEvent _).inter (he ▸
      Finset.measurableSet_biInter _ fun _ _ => measurableSet_lt (by fun_prop) measurable_const)
  have hp : ∀ᵐ a ∂P, a ∈ prefixEvent (k + 1) := by
    rw [ae_iff]
    change P (prefixEvent (k + 1))ᶜ = 0
    rw [show P = _ from conditionedPathLaw_toMeasure ν (prefix_ne_zero ν hreg k),
      cond_apply' (measurableSet_prefixEvent _).compl, inter_compl_self, measure_empty, mul_zero]
  have htop := tendsto_natCast_atTop_atTop.const_mul_atTop hγ
  have hPA := tendsto_measureReal_univ_of_ae_eventually P A hA (by
    filter_upwards [hp] with a ha
    have hsmall : ∀ᶠ n : ℕ in atTop,
        ∀ i ∈ Finset.range k, (a i : ℝ) < γ * (n : ℝ) := by
      rw [Finset.eventually_all]
      exact fun i _ => htop.eventually_gt_atTop _
    exact hsmall.mono fun n hn => ⟨ha, fun i hi => hn i (Finset.mem_range.mpr hi)⟩)
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => Eventually.of_forall fun _ =>
    measureReal_le_one.trans_lt hb⟩
  obtain ⟨l, u, hlu, hsub⟩ :=
    ((tendsto_linear_ratio_rpow (ρ := -β) hγ).eventually_const_lt ha).exists_Ioo_subset
  obtain ⟨c, hγc, hcu⟩ := exists_between hlu.2
  let δ := c - γ
  have hδ : 0 < δ := sub_pos.mpr hγc
  have hc : γ + δ = c := by dsimp [δ]; ring
  let C (n : ℕ) : Set (ℕ → ℤ) := {b | ∀ i ≤ n, -c * n ≤ (walkPath b i : ℝ)}
  let D (n : ℕ) : Set (ℕ → ℤ) := {b | ∀ i < n, (b i : ℝ) < γ * n}
  let B (n : ℕ) : Set (ℕ → ℤ) := C n ∩ D n
  have hC (n : ℕ) : MeasurableSet (C n) := by
    have he : C n = ⋂ i ∈ Finset.range (n + 1), {b | -c * n ≤ (walkPath b i : ℝ)} := by
      ext
      simp [C]
    rw [he]
    exact Finset.measurableSet_biInter _ fun i _ => measurableSet_le measurable_const
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_walkPath i))
  have hD (n : ℕ) : MeasurableSet (D n) := by
    have he : D n = ⋂ i ∈ Finset.range n, {b | (b i : ℝ) < γ * n} := by ext; simp [D]
    rw [he]
    exact Finset.measurableSet_biInter _ fun _ _ => measurableSet_lt (by fun_prop) measurable_const
  have hB (n : ℕ) : MeasurableSet (B n) := (hC n).inter (hD n)
  have hQC := tendsto_measureReal_univ_of_ae_eventually Q C hC (by
    filter_upwards [ae_walk_average ν hint hmean] with b hb
    exact (eventually_suffix_controls hγ hδ hb).mono fun n hn => by
      change ∀ i ≤ n, -c * (n : ℝ) ≤ (walkPath b i : ℝ)
      simpa only [hc] using hn.1)
  have hQD : Tendsto (fun n => Q.real (D n)) atTop (𝓝 1) :=
    tendsto_iidStepLaw_noLargeJump ν hβ hγ hreg
  have hQB : Tendsto (fun n => Q.real (B n)) atTop (𝓝 1) :=
    tendsto_measureReal_inter Q C D hC hD hQC hQD
  have hratio := tendsto_regVary_linear_ratio hreg hγ (hγ.trans hγc)
  have hprod := hPA.mul (hratio.mul hQB)
  rw [mul_one, one_mul] at hprod
  filter_upwards [hprod.eventually_const_lt (hsub ⟨hlu.1.trans hγc, hcu⟩),
    eventually_gt_atTop k] with n hn hk
  refine hn.trans_le ?_
  let S : Set ℤ := {z | c * (n : ℝ) ≤ (z : ℝ)}
  let R := (tailStepLaw ν (γ * (n : ℝ))).toMeasure
  have hS : R.real S = rightTail ν (c * (n : ℝ)) / rightTail ν (γ * (n : ℝ)) :=
    cond_real_tail_ratio ν (tail_ne_zero ν hreg _)
      (mul_le_mul_of_nonneg_right hγc.le (Nat.cast_nonneg n))
  change P.real (A n) * (_ * Q.real (B n)) ≤ _
  rw [← hS, ← measureReal_prod_prod, ← measureReal_prod_prod, oneBigJumpAtLaw_toMeasure,
    show ((P.prod (R.prod Q)).map _).real _ =
      (P.prod (R.prod Q)).real
        ((fun q => spliceIncrements k q.1 q.2.1 q.2.2) ⁻¹' oneLargeJumpGoodEvent γ n) by
      rw [measureReal_def, Measure.map_apply (measurable_spliceIncrements k)
        (measurableSet_oneLargeJumpGoodEvent γ n), ← measureReal_def]]
  refine measureReal_mono ?_ (measure_ne_top (P.prod (R.prod Q)) _)
  rintro ⟨a, x, b⟩ ⟨⟨hap, ha⟩, hx, hb, hb'⟩
  exact splice_mem_goodEvent hk hδ.le hap ha (by simpa only [hc, S, mem_ofPred_eq] using hx)
    (by simpa only [C, mem_ofPred_eq, hc] using hb)
    (by simpa only [D, mem_ofPred_eq] using hb')

private theorem map_splice_iid (ν : Measure ℤ) [IsProbabilityMeasure ν] (k : ℕ) :
    ((iidStepLaw ν).toMeasure.prod (ν.prod (iidStepLaw ν).toMeasure)).map
      (fun q => spliceIncrements k q.1 q.2.1 q.2.2) = (iidStepLaw ν).toMeasure := by
  let μ := (iidStepLaw ν).toMeasure
  let A (ω : ℕ → ℤ) (i : ℕ) := if i < k then ω i else 0
  let X (ω : ℕ → ℤ) := ω k
  let B (ω : ℕ → ℤ) (i : ℕ) := ω (k + 1 + i)
  let XB (ω : ℕ → ℤ) := (X ω, B ω)
  let AXB (ω : ℕ → ℤ) := (A ω, XB ω)
  let F (q : (ℕ → ℤ) × ℤ × (ℕ → ℤ)) := spliceIncrements k q.1 q.2.1 q.2.2
  have hA : Measurable A := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < k <;> simp [A, hi, measurable_pi_apply]
  have hX : Measurable X := measurable_pi_apply k
  have hB : Measurable B := by
    dsimp [B]
    fun_prop
  have hXB : Measurable XB := hX.prodMk hB
  have hF : Measurable F := measurable_spliceIncrements k
  have hi : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) μ :=
    iIndepFun_infinitePi (X := fun _ (z : ℤ) => z) (fun _ => measurable_id)
  have hXlaw : μ.map X = ν := Measure.infinitePi_map_eval _ k
  have hBlaw : μ.map B = μ :=
    Measure.map_infinitePi_infinitePi_of_inj
      (fun i j (h : k + 1 + i = k + 1 + j) => by omega)
  have hlaw : μ.map XB = ν.prod μ := by
    let f (a : ({k} : Set ℕ) → ℤ) := a ⟨k, rfl⟩
    let g (a : Ioi k → ℤ) (i : ℕ) := a ⟨k + 1 + i, by
      change k < k + 1 + i
      omega⟩
    have hind := hi.indepFun_set {k} (Ioi k) (by simp) (fun i => measurable_pi_apply i)
    have hind' : IndepFun X B μ := hind.comp (measurable_pi_apply _ : Measurable f)
      (by dsimp [g]; fun_prop : Measurable g)
    exact (hind'.map_prod_eq_prod_map_map hX.aemeasurable hB.aemeasurable).trans
      (by rw [hXlaw, hBlaw])
  have hsplit : μ.map AXB = (μ.map A).prod (ν.prod μ) := by
    let f (a : Iio k → ℤ) (i : ℕ) := if h : i < k then a ⟨i, h⟩ else 0
    let g (a : Ici k → ℤ) := (a ⟨k, mem_Ici.mpr le_rfl⟩, fun i => a ⟨k + 1 + i, by
      change k ≤ k + 1 + i
      omega⟩)
    have hf : Measurable f := by
      apply Measurable.of_eval
      intro i
      by_cases h : i < k
      · simpa only [f, dite_eq_left h] using (measurable_pi_apply (⟨i, h⟩ : Iio k))
      · simp [f, h]
    have hg : Measurable g := by
      dsimp [g]
      fun_prop
    have hind := hi.indepFun_set (Iio k) (Ici k) (by simp) (fun i => measurable_pi_apply i)
    have hind' : IndepFun A XB μ := hind.comp hf hg
    exact (hind'.map_prod_eq_prod_map_map hA.aemeasurable hXB.aemeasurable).trans
      (by rw [hlaw])
  have hleft : F ∘ Prod.map A (id : ℤ × (ℕ → ℤ) → _) = F := by
    funext q i
    by_cases h : i < k <;> simp [F, A, spliceIncrements, h]
  have hright : F ∘ AXB = id := by
    funext ω i
    change spliceIncrements k (A ω) (X ω) (B ω) i = ω i
    rcases lt_trichotomy i k with h | rfl | h
    · simp [A, spliceIncrements, h]
    · simp [X]
    · have he : k + 1 + (i - k - 1) = i := by omega
      simp [spliceIncrements, not_lt.mpr h.le, h.ne', B, he]
  change (μ.prod (ν.prod μ)).map F = μ
  calc
    _ = ((μ.map A).prod (ν.prod μ)).map F := by
      have hm := Measure.map_prod_map μ (ν.prod μ) hA measurable_id
      rw [Measure.map_id] at hm
      rw [hm, Measure.map_map hF (hA.prodMap measurable_id), hleft]
    _ = μ := by
      rw [← hsplit, Measure.map_map hF (hA.prodMk hXB), hright, Measure.map_id]

private def jumpPrefixEvent (k : ℕ) (x : ℝ) : Set (ℕ → ℤ) :=
  prefixEvent (k + 1) ∩ {ω | x ≤ (ω k : ℝ)}

private theorem measurableSet_jumpPrefixEvent (k : ℕ) (x : ℝ) :
    MeasurableSet (jumpPrefixEvent k x) :=
  (measurableSet_prefixEvent _).inter (measurableSet_le measurable_const (by fun_prop))

private theorem weighted_oneBigJumpAtLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ}
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (n k : ℕ)
    {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    survivalTail ν (k + 1) * (oneBigJumpAtLaw ν γ n k).toMeasure.real S =
      (iidStepLaw ν).toMeasure.real (S ∩ jumpPrefixEvent k (γ * n)) /
        rightTail ν (γ * n) := by
  let μ := (iidStepLaw ν).toMeasure
  let P := prefixEvent (k + 1)
  let V : Set ℤ := {z | γ * (n : ℝ) ≤ (z : ℝ)}
  let E := jumpPrefixEvent k (γ * n)
  let F (q : (ℕ → ℤ) × ℤ × (ℕ → ℤ)) := spliceIncrements k q.1 q.2.1 q.2.2
  have hF : Measurable F := measurable_spliceIncrements k
  have hP : μ P ≠ 0 := prefix_ne_zero ν hreg k
  have hV : ν V ≠ 0 := tail_ne_zero ν hreg _
  have hpre : F ⁻¹' E = P ×ˢ (V ×ˢ univ) := by
    ext q
    change (F q ∈ P ∧ γ * (n : ℝ) ≤ (F q k : ℝ)) ↔
      q.1 ∈ P ∧ q.2.1 ∈ V ∧ q.2.2 ∈ (univ : Set (ℕ → ℤ))
    simp only [F, spliceIncrements_apply_self, mem_univ, and_true, V, mem_ofPred_eq]
    have hp : spliceIncrements k q.1 q.2.1 q.2.2 ∈ P ↔ q.1 ∈ P := by
      change (∀ i < k + 1, 0 ≤ walkPath _ i) ↔ (∀ i < k + 1, 0 ≤ walkPath _ i)
      simp only [Nat.lt_succ_iff]
      exact ⟨fun h i hi => walkPath_splice_before _ _ _ _ _ hi ▸ h i hi,
        fun h i hi => (walkPath_splice_before _ _ _ _ _ hi).symm ▸ h i hi⟩
    rw [hp]
  have hrestrict : ((μ.restrict P).prod ((ν.restrict V).prod μ)).map F = μ.restrict E := by
    rw [← Measure.restrict_univ (μ := μ), Measure.prod_restrict, Measure.prod_restrict,
      ← hpre, ← Measure.restrict_map hF (measurableSet_jumpPrefixEvent _ _),
      Measure.restrict_univ, map_splice_iid]
  have he : (oneBigJumpAtLaw ν γ n k).toMeasure =
      ((μ P)⁻¹ * (ν V)⁻¹) • μ.restrict E := by
    rw [oneBigJumpAtLaw_toMeasure, conditionedPathLaw_toMeasure ν hP, tailStepLaw_toMeasure ν hV]
    change (((μ P)⁻¹ • μ.restrict P).prod
      (((ν V)⁻¹ • ν.restrict V).prod μ)).map F = _
    rw [Measure.prod_smul_left (ν := μ) ((ν V)⁻¹), Measure.prod_smul_left,
      Measure.prod_smul_right,
      smul_smul, Measure.map_smul _ hF.aemeasurable, hrestrict]
  rw [he, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv, Measure.restrict_apply hS]
  change (μ P).toReal * (((μ P).toReal)⁻¹ * ((ν V).toReal)⁻¹ *
    (μ (S ∩ E)).toReal) = (μ (S ∩ E)).toReal / (ν V).toReal
  have hP' := ENNReal.toReal_ne_zero.mpr ⟨hP, measure_ne_top _ _⟩
  field_simp

/-- The comparison mass on the good event contributed by jumps at coordinates below `n`. -/
private noncomputable def goodSubmass
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (γ : ℝ) (n : ℕ)
    (S : Set (ℕ → ℤ)) : ℝ :=
  ∑ k ∈ Finset.range n, (survivalTail ν (k + 1) / expectedHittingTime ν) *
    (oneBigJumpAtLaw ν γ n k).toMeasure.real (S ∩ oneLargeJumpGoodEvent γ n)

private theorem tendsto_goodSubmass_univ
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hs : Summable (fun k : ℕ => survivalTail ν (k + 1)))
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n => goodSubmass ν γ n univ) atTop (𝓝 1) := by
  let w (k : ℕ) := survivalTail ν (k + 1) / expectedHittingTime ν
  have hE := zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg ENNReal.toReal_nonneg hE.le
  have hwSum : (∑' k, w k) = 1 := by
    rw [show (∑' k, w k) = _ from tsum_div_const, ← expectedHittingTime, div_self hE.ne']
  let f (n k : ℕ) := if k < n then w k *
    (oneBigJumpAtLaw ν γ n k).toMeasure.real (oneLargeJumpGoodEvent γ n) else 0
  have ht := tendsto_tsum_of_dominated_convergence (hs.div_const (expectedHittingTime ν))
    (f := f) (g := w) (fun k => by
      simpa only [mul_one] using
        ((tendsto_oneBigJumpAtLaw_goodEvent ν hβ hγ hint hmean hreg k).const_mul (w k)).congr'
          ((eventually_gt_atTop k).mono fun n hn => (ite_eq_left hn).symm))
    (Eventually.of_forall fun n k => by
      by_cases h : k < n
      · rw [show f n k = _ from ite_eq_left h,
          Real.norm_of_nonneg (mul_nonneg (hw k) measureReal_nonneg)]
        exact mul_le_of_le_one_right (hw k) measureReal_le_one
      · simpa only [f, ite_eq_right h, norm_zero] using hw k)
  rw [hwSum] at ht
  apply ht.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range n) (fun i hi => by
    simp [f, show ¬i < n by simpa using hi])]
  simp only [goodSubmass, univ_inter]
  exact Finset.sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.mp hk)

private theorem goodSubmass_le
    (ν : Measure ℤ) [IsProbabilityMeasure ν] (γ : ℝ) (n : ℕ)
    (hs : Summable (fun k : ℕ => survivalTail ν (k + 1)))
    {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    goodSubmass ν γ n S ≤ (oneBigJumpPathLaw ν γ n).toMeasure.real S := by
  let w (k : ℕ) := survivalTail ν (k + 1) / expectedHittingTime ν
  let M (k : ℕ) := (oneBigJumpAtLaw ν γ n k).toMeasure
  have hE := zero_lt_one.trans_le (one_le_expectedHittingTime ν hs)
  have hw (k : ℕ) : 0 ≤ w k := div_nonneg ENNReal.toReal_nonneg hE.le
  have hs' : Summable (fun k => w k * (M k).real S) :=
    (hs.div_const _).of_nonneg_of_le (fun k => mul_nonneg (hw k) measureReal_nonneg)
      (fun k => mul_le_of_le_one_right (hw k) measureReal_le_one)
  calc
    goodSubmass ν γ n S ≤ ∑ k ∈ Finset.range n, w k * (M k).real S := by
      exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
        (measureReal_mono inter_subset_left (measure_ne_top (M k) S)) (hw k)
    _ ≤ ∑' k, w k * (M k).real S :=
      hs'.sum_le_tsum _ fun k _ => mul_nonneg (hw k) measureReal_nonneg
    _ = _ := by
      rw [oneBigJumpPathLaw_toMeasure ν γ n hs, measureReal_def, Measure.sum_apply _ hS,
        ENNReal.tsum_toReal_eq (fun k => by
          rw [Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
      simp only [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (hw _), measureReal_def, w, M]

/-- Under the stated hypotheses, the comparison law asymptotically concentrates on `Gₙ`. -/
theorem tendsto_oneBigJumpPathLaw_mem_goodEvent
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ =>
      (oneBigJumpPathLaw ν γ n).toMeasure.real (oneLargeJumpGoodEvent γ n))
      atTop (𝓝 1) := by
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_goodSubmass_univ ν hβ hγ hint hmean
    hs hreg) tendsto_const_nhds (fun n => ?_) (fun _ => measureReal_le_one)
  simpa only [goodSubmass, univ_inter, inter_self] using
    goodSubmass_le ν γ n hs (measurableSet_oneLargeJumpGoodEvent γ n)

private theorem goodSubmass_eq
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ}
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) (n : ℕ)
    {S : Set (ℕ → ℤ)} (hS : MeasurableSet S) :
    goodSubmass ν γ n S =
      (survivalTail ν n / (expectedHittingTime ν * rightTail ν (γ * n))) *
        (conditionedPathLaw ν n).toMeasure.real (S ∩ oneLargeJumpGoodEvent γ n) := by
  classical
  let G := oneLargeJumpGoodEvent γ n
  let μ := (iidStepLaw ν).toMeasure
  let D (k : ℕ) := (S ∩ G) ∩ jumpPrefixEvent k (γ * n)
  have hG := measurableSet_oneLargeJumpGoodEvent γ n
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (hS.inter hG).inter (measurableSet_jumpPrefixEvent k _)
  have hunion : (⋃ k ∈ Finset.range n, D k) = S ∩ G := by
    ext ω
    refine ⟨fun h => (mem_iUnion₂.mp h).choose_spec.choose_spec.1, fun h => ?_⟩
    obtain ⟨hsurv, k, ⟨hk, hj⟩, _⟩ := mem_oneLargeJumpGoodEvent.mp h.2
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, h,
      fun i hi => hsurv i (by omega), hj⟩
  have hdisj : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint D := by
    intro i hi j hj hij
    change Disjoint (D i) (D j)
    rw [Set.disjoint_left]
    intro ω hωi hωj
    obtain ⟨_, k, _, huniq⟩ := mem_oneLargeJumpGoodEvent.mp hωi.1.2
    exact hij ((huniq i ⟨Finset.mem_range.mp hi, hωi.2.2⟩).trans
      (huniq j ⟨Finset.mem_range.mp hj, hωj.2.2⟩).symm)
  have hsum := measureReal_biUnion_finset (μ := μ) hdisj (fun k _ => hD k)
  rw [hunion] at hsum
  have hcond : survivalTail ν n * (conditionedPathLaw ν n).toMeasure.real (S ∩ G) =
      μ.real (S ∩ G) := by
    rcases n with _ | n
    · have he : G = ∅ := by
        ext ω
        simp [G, mem_oneLargeJumpGoodEvent, ExistsUnique]
      simp [he]
    · have hn := prefix_ne_zero ν hreg n
      rw [conditionedPathLaw_toMeasure ν hn, measureReal_def, cond_apply' (hS.inter hG)]
      have he : prefixEvent (n + 1) ∩ (S ∩ G) = S ∩ G :=
        inter_eq_right.mpr fun ω hω i hi =>
          (mem_oneLargeJumpGoodEvent.mp hω.2).1 i (by omega)
      rw [he, ENNReal.toReal_mul, ENNReal.toReal_inv,
        survivalTail_eq_measureReal_prefixEvent, measureReal_def, measureReal_def]
      have hc := ENNReal.toReal_ne_zero.mpr ⟨hn, measure_ne_top _ _⟩
      field_simp
      rfl
  calc
    goodSubmass ν γ n S =
        ∑ k ∈ Finset.range n, μ.real (D k) /
          (expectedHittingTime ν * rightTail ν (γ * n)) := by
      apply Finset.sum_congr rfl
      intro k _
      have h := weighted_oneBigJumpAtLaw ν (γ := γ) hreg n k (hS.inter hG)
      change (survivalTail ν (k + 1) / expectedHittingTime ν) *
        (oneBigJumpAtLaw ν γ n k).toMeasure.real (S ∩ G) = _
      rw [div_mul_eq_mul_div, h, div_div, mul_comm (rightTail ν (γ * n))]
    _ = μ.real (S ∩ G) / (expectedHittingTime ν * rightTail ν (γ * n)) := by
      rw [← Finset.sum_div, ← hsum]
    _ = _ := by rw [← hcond, div_mul_eq_mul_div]

/-- Whole-product-path, full-`L¹` total variation between the conditioned and comparison laws.
This is Theorem `thm:dTV` of [KortchemskiRichier2020] for integer downward-skip-free steps. -/
theorem tendsto_tvDist_conditionedPathLaw_oneBigJumpPathLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => tvDist (conditionedPathLaw ν n).toMeasure
      (oneBigJumpPathLaw ν γ n).toMeasure) atTop (𝓝 0) := by
  have hs := summable_survivalTail_add_one ν hγ hint hmean hskip
  let r (n : ℕ) := survivalTail ν n / (expectedHittingTime ν * rightTail ν (γ * n))
  have hr := tendsto_survivalTail_div_expectedHittingTime_mul_rightTail ν hβ hγ
    hint hmean hskip hreg
  have hL := tendsto_goodSubmass_univ ν hβ hγ hint hmean hs hreg
  have hb := (((hr.sub_const 1).abs).add ((tendsto_const_nhds (x := (1 : ℝ))).sub hL)).const_mul 2
  simp only [sub_self, abs_zero, add_zero, mul_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
  let P := (conditionedPathLaw ν n).toMeasure
  let Q := (oneBigJumpPathLaw ν γ n).toMeasure
  let L := goodSubmass ν γ n
  let G := oneLargeJumpGoodEvent γ n
  have hr₀ : 0 ≤ r n := div_nonneg ENNReal.toReal_nonneg (mul_nonneg
    (one_le_expectedHittingTime ν hs |>.trans' zero_le_one) ENNReal.toReal_nonneg)
  change tvDist P Q ≤ 2 * (|r n - 1| + (1 - L univ))
  apply tvDist_le_of_forall_set_prob
  have hd (S : Set (ℕ → ℤ)) (hS : MeasurableSet S) : L S = r n * P.real (S ∩ G) :=
    goodSubmass_eq ν hreg n hS
  have hupper (S : Set (ℕ → ℤ)) (hS : MeasurableSet S) :
      Q.real S - P.real S ≤ |r n - 1| + (1 - L univ) := by
    have hcomp := goodSubmass_le ν γ n hs hS.compl
    change L Sᶜ ≤ Q.real Sᶜ at hcomp
    have hsum : L S + L Sᶜ = L univ := by
      rw [hd S hS, hd Sᶜ hS.compl, hd univ MeasurableSet.univ, univ_inter, ← mul_add,
        inter_comm S G, ← sdiff_eq_compl_inter (s := G) (t := S)]
      rw [measureReal_inter_add_sdiff hS (measure_ne_top P G)]
    have hstay : L S ≤ r n * P.real S :=
      (hd S hS).trans_le (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) hr₀)
    have hratio : (r n - 1) * P.real S ≤ |r n - 1| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) measureReal_nonneg).trans
        (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one)
    have htotal : Q.real S + Q.real Sᶜ = 1 := by
      simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := Q) hS
    linarith
  intro S hS
  apply abs_sub_le_iff.mpr
  have hp : P.real S + P.real Sᶜ = 1 := by
    simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := P) hS
  have hq : Q.real S + Q.real Sᶜ = 1 := by
    simpa [measureReal_def] using measureReal_add_measureReal_compl (μ := Q) hS
  exact ⟨by linarith [hupper Sᶜ hS.compl], hupper S hS⟩

/-- The same full-`L¹` TV convergence holds after the measurable `walkPath` pushforward, hence for
the whole integer position paths used by the paper after coordinatewise casting. -/
theorem tendsto_tvDist_walkPath_conditionedPathLaw_oneBigJumpPathLaw
    (ν : Measure ℤ) [IsProbabilityMeasure ν] {β γ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hint : Integrable (fun z : ℤ => (z : ℝ)) ν) (hmean : mean ν = -γ)
    (hskip : ν {z : ℤ | z < -1} = 0)
    (hreg : IsRegVaryAtTop (rightTail ν) (-β)) :
    Tendsto (fun n : ℕ => tvDist ((conditionedPathLaw ν n).toMeasure.map walkPath)
      ((oneBigJumpPathLaw ν γ n).toMeasure.map walkPath)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_tvDist_conditionedPathLaw_oneBigJumpPathLaw ν hβ hγ hint hmean hskip hreg)
    (fun _ => ENNReal.toReal_nonneg) (fun n => ?_)
  exact tvDist_map_le _ _ _ measurable_walkPath_fun

end BGW.Probability.RandomWalk
