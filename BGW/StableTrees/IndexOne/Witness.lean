/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.IndexOne.Bridge
public import BGW.StableTrees.Attraction.TailTransfer
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit index-one offspring law

Constructs `indexOneWitness`, a new offspring law defined by its tail, not by local-form estimates:
`μ[j, ∞) = 1 / (j log(j + e)^2)` for `j ≥ 1`. Proves that its mean is finite and
that its step law satisfies `IsIndexOneStepLaw`. The logarithmic-ratio lemma is ported from
`P45Tail.lean` in the formalization of arXiv:2503.07530 (Kortchemski–Vetter); the
telescoping PMF construction follows the pattern of BGW's `StableLawWitness.lean`,
with a new summability proof using the integral test.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace BGW.StableTrees.IndexOne
open BGW.Analysis.RegularVariation

open BGW.StableTrees BGW.StableTrees.Attraction
open BGW.StableTrees.Attraction.TailTransfer

/-- The slowly varying logarithmic factor in the tail of the explicit witness. -/
noncomputable def indexOneLogScale (x : ℝ) : ℝ := 1 / Real.log (x + Real.exp 1) ^ 2

/-- The prescribed tail of the explicit witness, extended by the value `1` at zero. -/
noncomputable def indexOneTail (j : ℕ) : ℝ :=
  if j = 0 then 1 else 1 / ((j : ℝ) * Real.log (j + Real.exp 1) ^ 2)

private noncomputable def witnessTailReal (x : ℝ) : ℝ :=
  1 / (x * Real.log (x + Real.exp 1) ^ 2)

private lemma witness_shiftedLog_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.log (x + Real.exp 1) := by
  apply Real.log_pos
  have he : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

private lemma witnessTail_pos (j : ℕ) : 0 < indexOneTail j := by
  by_cases hj : j = 0
  · simp [indexOneTail, hj]
  · simp only [indexOneTail, hj, ↓reduceIte]
    have hjpos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    exact div_pos zero_lt_one
      (mul_pos hjpos (sq_pos_of_pos (witness_shiftedLog_pos hjpos)))

private lemma witnessTail_one_lt_one : indexOneTail 1 < 1 := by
  have hlog : 1 < Real.log ((1 : ℝ) + Real.exp 1) := by
    apply Real.lt_log_iff_exp_lt (by positivity) |>.2
    linarith
  have hlog0 := witness_shiftedLog_pos (show (0 : ℝ) < 1 by norm_num)
  simp only [indexOneTail, one_ne_zero, ↓reduceIte, Nat.cast_one, one_mul]
  rw [div_lt_one (sq_pos_of_pos hlog0)]
  nlinarith

private lemma witnessTail_le_one (j : ℕ) : indexOneTail j ≤ 1 := by
  by_cases hj : j = 0
  · simp [indexOneTail, hj]
  · have hjpos : 0 < (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    have hlog : 1 ≤ Real.log ((j : ℝ) + Real.exp 1) := by
      have hx : Real.exp 1 ≤ (j : ℝ) + Real.exp 1 := by
        have hjnonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    simp only [indexOneTail, hj, ↓reduceIte]
    rw [div_le_one (mul_pos hjpos (sq_pos_of_pos (witness_shiftedLog_pos hjpos)))]
    have hjsq : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj
    nlinarith [sq_nonneg (Real.log ((j : ℝ) + Real.exp 1) - 1)]

private lemma witnessTail_antitone : Antitone indexOneTail := by
  intro m n hmn
  by_cases hm : m = 0
  · subst m
    simpa only [indexOneTail, ↓reduceIte] using witnessTail_le_one n
  · have hn : n ≠ 0 := by omega
    simp only [indexOneTail, hm, hn, ↓reduceIte]
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    apply div_le_div_of_nonneg_left zero_le_one
      (mul_pos hmpos (sq_pos_of_pos (witness_shiftedLog_pos hmpos)))
    have hlog : Real.log ((m : ℝ) + Real.exp 1) ≤ Real.log ((n : ℝ) + Real.exp 1) :=
      Real.log_le_log (by positivity) (by linarith)
    apply mul_le_mul hmn' (by nlinarith [witness_shiftedLog_pos hmpos])
      (sq_nonneg _) (by positivity)

private lemma witnessTail_tendsto_zero : Tendsto indexOneTail atTop (𝓝 0) := by
  have hupper : ∀ n : ℕ, indexOneTail (n + 1) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    simp only [indexOneTail, Nat.succ_ne_zero, ↓reduceIte]
    push_cast
    have hlog : 1 ≤ Real.log (((n : ℝ) + 1) + Real.exp 1) := by
      have hx : Real.exp 1 ≤ ((n : ℝ) + 1) + Real.exp 1 := by
        have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    calc
      (n : ℝ) + 1 = ((n : ℝ) + 1) * 1 := by ring
      _ ≤ ((n : ℝ) + 1) * Real.log (((n : ℝ) + 1) + Real.exp 1) ^ 2 := by
        gcongr
        nlinarith
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  exact squeeze_zero' (Eventually.of_forall fun n => (witnessTail_pos n).le)
    (eventually_atTop.2 ⟨1, fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      simpa only [Nat.add_comm 1 m, Nat.cast_add, Nat.cast_one] using hupper m⟩) hlim

/-- Logarithms of affine-rescaled large arguments are asymptotic. -/
theorem tendsto_log_mul_add_div_log_add_atTop {a : ℝ} (ha : 0 < a) (b d : ℝ) :
    Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d)) atTop (𝓝 1) := by
  have hax : Tendsto (fun x : ℝ => a * x) atTop atTop := tendsto_id.const_mul_atTop ha
  have hxd : Tendsto (fun x : ℝ => x + d) atTop atTop :=
    tendsto_atTop_add_const_right _ d tendsto_id
  have hlogden : Tendsto (fun x : ℝ => Real.log (x + d)) atTop atTop :=
    Real.tendsto_log_atTop.comp hxd
  have h₁ : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (a * x))
      atTop (𝓝 0) := (Real.tendsto_log_comp_add_sub_log b).comp hax
  have h₂ : Tendsto (fun x : ℝ => Real.log (a * x) - Real.log x)
      atTop (𝓝 (Real.log a)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul ha.ne' hx.ne']
    ring
  have h₃ : Tendsto (fun x : ℝ => Real.log x - Real.log (x + d)) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using (Real.tendsto_log_comp_add_sub_log d).neg
  have hraw := (h₁.add h₂).add h₃
  have hraw' : Tendsto (fun x : ℝ =>
      (Real.log (a * x + b) - Real.log (a * x)) +
        (Real.log (a * x) - Real.log x) + (Real.log x - Real.log (x + d)))
      atTop (𝓝 (Real.log a)) := by simpa only [zero_add, add_zero] using hraw
  have hsub : Tendsto (fun x : ℝ => Real.log (a * x + b) - Real.log (x + d))
      atTop (𝓝 (Real.log a)) := by
    apply hraw'.congr'
    filter_upwards [] with x
    ring
  have htrend := (tendsto_const_nhds (x := (1 : ℝ))).add (hsub.div_atTop hlogden)
  have hfinal : Tendsto (fun x : ℝ => Real.log (a * x + b) / Real.log (x + d))
      atTop (𝓝 (1 + 0)) := by
    apply htrend.congr'
    filter_upwards [hxd.eventually_gt_atTop 1] with x hx
    have hlog : Real.log (x + d) ≠ 0 := (Real.log_pos hx).ne'
    field_simp [hlog]
    ring
  simpa using hfinal

private lemma witnessLogScale_measurable : Measurable indexOneLogScale := by
  unfold indexOneLogScale
  fun_prop

private lemma witnessLogScale_nonneg {x : ℝ} (_hx : 0 < x) : 0 ≤ indexOneLogScale x := by
  exact div_nonneg zero_le_one (sq_nonneg _)

private lemma witnessLogScale_slowlyVarying : SlowlyVarying indexOneLogScale := by
  intro a ha
  have hlog := (tendsto_log_mul_add_div_log_add_atTop ha (Real.exp 1) (Real.exp 1)).inv₀
    one_ne_zero
  have hpow := hlog.pow 2
  have heq : (fun x : ℝ => indexOneLogScale (a * x) / indexOneLogScale x) =ᶠ[atTop]
      (fun x : ℝ => (Real.log (a * x + Real.exp 1) /
        Real.log (x + Real.exp 1))⁻¹ ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h₁ := witness_shiftedLog_pos (mul_pos ha hx)
    have h₂ := witness_shiftedLog_pos hx
    dsimp only [indexOneLogScale, Pi.inv_apply, Pi.pow_apply]
    field_simp [h₁.ne', h₂.ne']
  simpa only [inv_one, one_pow] using hpow.congr' heq.symm

private lemma witnessTailReal_antitone : AntitoneOn witnessTailReal (Set.Ici 1) := by
  intro x hx y hy hxy
  have hxpos : 0 < x := by linarith [show (1 : ℝ) ≤ x from hx]
  have hypos : 0 < y := by linarith [show (1 : ℝ) ≤ y from hy]
  dsimp only [witnessTailReal]
  apply div_le_div_of_nonneg_left zero_le_one
    (mul_pos hxpos (sq_pos_of_pos (witness_shiftedLog_pos hxpos)))
  have hlog : Real.log (x + Real.exp 1) ≤ Real.log (y + Real.exp 1) :=
    Real.log_le_log (by positivity) (by linarith)
  exact mul_le_mul hxy (by nlinarith [witness_shiftedLog_pos hxpos]) (sq_nonneg _) (by positivity)

private lemma witnessTailReal_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ witnessTailReal x := by
  have hxpos : 0 < x := by linarith
  exact div_nonneg zero_le_one (mul_nonneg hxpos.le (sq_nonneg _))

private lemma witnessTailReal_integrable :
    IntegrableOn witnessTailReal (Set.Ioi 3) := by
  let g : ℝ → ℝ := fun x => x⁻¹ / Real.log x ^ 2
  have hg : IntegrableOn g (Set.Ioi 3) :=
    integrableOn_inv_div_log_sq_Ioi (by norm_num : (1 : ℝ) < 3)
  apply hg.mono'
  · exact (by unfold witnessTailReal; fun_prop : Measurable witnessTailReal).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hxpos : 0 < x := by linarith [show (3 : ℝ) < x from hx]
    have hx1 : 1 < x := by linarith [show (3 : ℝ) < x from hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (witnessTailReal_nonneg (by linarith))]
    dsimp only [witnessTailReal, g]
    rw [← one_div x, div_div]
    apply one_div_le_one_div_of_le
      (mul_pos hxpos (sq_pos_of_pos (Real.log_pos hx1)))
    apply mul_le_mul le_rfl (sq_le_sq₀ (Real.log_pos hx1).le
      (witness_shiftedLog_pos hxpos).le |>.2
      (Real.log_le_log hxpos (by linarith [Real.exp_pos 1] : x ≤ x + Real.exp 1)))
      (sq_nonneg _) hxpos.le

set_option maxHeartbeats 1000000 in
-- The integral test needs extra definitional unfolding for the shifted logarithmic denominator.
private lemma witnessTail_summable : Summable indexOneTail := by
  have hanti : AntitoneOn witnessTailReal (Set.Ici 3) :=
    witnessTailReal_antitone.mono (Set.Ici_subset_Ici.mpr (by norm_num : (1 : ℝ) ≤ 3))
  have hreal : Summable (fun n : ℕ => witnessTailReal n) :=
    AntitoneOn.summable_of_integrableOn_Ioi (f := witnessTailReal) (N := 3)
      hanti witnessTailReal_integrable
      (fun x hx => witnessTailReal_nonneg (by linarith [show (3 : ℝ) < x from hx]))
  apply (summable_nat_add_iff (f := indexOneTail) 1).mp
  have hs : Summable (fun n : ℕ => witnessTailReal ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => witnessTailReal n) 1).mpr hreal
  refine hs.congr fun n => ?_
  simp only [indexOneTail, Nat.succ_ne_zero, ↓reduceIte, witnessTailReal,
    Nat.cast_add, Nat.cast_one]

private lemma witnessTailDiff_summable (k : ℕ) :
    Summable (fun n : ℕ => indexOneTail (n + k) - indexOneTail (n + (k + 1))) :=
  (((summable_nat_add_iff (f := indexOneTail) k).mpr witnessTail_summable).sub
    ((summable_nat_add_iff (f := indexOneTail) (k + 1)).mpr witnessTail_summable))

private lemma witnessTailDiff_tsum (k : ℕ) :
    ∑' n : ℕ, (indexOneTail (n + k) - indexOneTail (n + (k + 1))) = indexOneTail k := by
  have hsumk := witnessTail_summable.sum_add_tsum_nat_add k
  have hsumk1 := witnessTail_summable.sum_add_tsum_nat_add (k + 1)
  have hprefix : (∑ n ∈ Finset.range (k + 1), indexOneTail n) =
      (∑ n ∈ Finset.range k, indexOneTail n) + indexOneTail k := by
    rw [Finset.sum_range_succ]
  rw [Summable.tsum_sub ((summable_nat_add_iff k).mpr witnessTail_summable)
    ((summable_nat_add_iff (k + 1)).mpr witnessTail_summable)]
  rw [hprefix] at hsumk1
  linarith

/-- Unnormalized mass function of the explicit witness; its total mass is one. -/
noncomputable def witnessRaw : ℕ → ℝ≥0∞
  | 0 => ENNReal.ofReal (1 - indexOneTail 1)
  | n + 1 => ENNReal.ofReal (indexOneTail (n + 1) - indexOneTail (n + 2))

private def natSuccEquiv : ℕ ≃ {n : ℕ // n ≠ 0} where
  toFun n := ⟨n + 1, Nat.succ_ne_zero _⟩
  invFun n := n.val - 1
  left_inv n := by simp
  right_inv n := by
    rcases n with ⟨n, hn⟩
    apply Subtype.ext
    simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]

private def natAddEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun n := ⟨n + k, by omega⟩
  invFun n := n.val - k
  left_inv n := by simp
  right_inv n := by
    rcases n with ⟨n, hn⟩
    apply Subtype.ext
    exact Nat.sub_add_cancel hn

private lemma tsum_nat_succ_eq_tsum_ne_zero (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, f (n + 1) = ∑' n : ℕ, if n = 0 then 0 else f n := by
  classical
  calc
    ∑' n : ℕ, f (n + 1) = ∑' n : {n : ℕ // n ≠ 0}, f n.val := by
      simpa [natSuccEquiv] using
        (natSuccEquiv.tsum_eq (fun n : {n : ℕ // n ≠ 0} => f n.val))
    _ = ∑' n : ℕ, if n = 0 then 0 else f n := by
      calc
        _ = ∑' n : ℕ, {n : ℕ | n ≠ 0}.indicator (fun n => f n) n := tsum_subtype _ _
        _ = _ := by
          congr 1
          funext n
          by_cases hn : n = 0 <;> simp [hn]

/-- The raw masses have total mass one. -/
theorem witnessRaw_tsum : ∑' n, witnessRaw n = 1 := by
  classical
  have hdiff := ENNReal.ofReal_tsum_of_nonneg
    (fun n => sub_nonneg.mpr (witnessTail_antitone (by omega : n + 1 ≤ n + (1 + 1))))
    (by simpa only [Nat.add_assoc, Nat.reduceAdd] using witnessTailDiff_summable 1)
  have htel : ∑' n : ℕ, (indexOneTail (n + 1) - indexOneTail (n + 2)) =
      indexOneTail 1 := by simpa only [Nat.add_assoc, Nat.reduceAdd] using witnessTailDiff_tsum 1
  rw [htel] at hdiff
  have hshift := tsum_nat_succ_eq_tsum_ne_zero witnessRaw
  have hrawsucc : ∑' n : ℕ, witnessRaw (n + 1) = ENNReal.ofReal (indexOneTail 1) := by
    simpa [witnessRaw] using hdiff.symm
  calc
    ∑' n : ℕ, witnessRaw n = witnessRaw 0 +
        ∑' n : ℕ, if n = 0 then 0 else witnessRaw n :=
      ENNReal.summable.tsum_eq_add_tsum_ite' 0
    _ = ENNReal.ofReal (1 - indexOneTail 1) + ∑' n : ℕ, witnessRaw (n + 1) := by
      rw [← hshift]
      simp [witnessRaw]
    _ = 1 := by
      rw [hrawsucc, ← ENNReal.ofReal_add (sub_nonneg.mpr witnessTail_one_lt_one.le)
        (witnessTail_pos 1).le, sub_add_cancel]
      simp

/-- The explicit offspring law whose tail is `indexOneTail`. -/
noncomputable def indexOneWitness : PMF ℕ :=
  ⟨witnessRaw, ENNReal.summable.hasSum_iff.mpr witnessRaw_tsum⟩

private lemma indexOneWitness_zero : indexOneWitness 0 =
    ENNReal.ofReal (1 - indexOneTail 1) := by
  change witnessRaw 0 = _
  rfl

private lemma indexOneWitness_succ (n : ℕ) : indexOneWitness (n + 1) =
    ENNReal.ofReal (indexOneTail (n + 1) - indexOneTail (n + 2)) := by
  change witnessRaw (n + 1) = _
  rfl

private lemma indexOneWitness_measure_Ici_succ (k : ℕ) :
    indexOneWitness.toMeasure (Set.Ici (k + 1)) = ENNReal.ofReal (indexOneTail (k + 1)) := by
  classical
  have hdiff := ENNReal.ofReal_tsum_of_nonneg
    (fun n => sub_nonneg.mpr
      (witnessTail_antitone (by omega : n + (k + 1) ≤ n + (k + 1 + 1))))
    (witnessTailDiff_summable (k + 1))
  rw [witnessTailDiff_tsum (k + 1)] at hdiff
  have htail : (∑' n : ℕ, (Set.Ici (k + 1)).indicator indexOneWitness n) =
      ∑' n : {n : ℕ // k ≤ n}, ENNReal.ofReal
        (indexOneTail (n.val + 1) - indexOneTail (n.val + 2)) := by
    calc
      _ = ∑' n : ℕ, if k ≤ n then indexOneWitness (n + 1) else 0 := by
        let F := (Set.Ici (k + 1)).indicator indexOneWitness
        have hF0 : F 0 = 0 := by simp [F]
        have hsplit : (∑' n : ℕ, F n) = ∑' n : ℕ, F (n + 1) := by
          calc
            _ = F 0 + ∑' n : ℕ, if n = 0 then 0 else F n :=
              ENNReal.summable.tsum_eq_add_tsum_ite' 0
            _ = ∑' n : ℕ, if n = 0 then 0 else F n := by rw [hF0, zero_add]
            _ = _ := (tsum_nat_succ_eq_tsum_ne_zero F).symm
        change (∑' n : ℕ, F n) = _
        rw [hsplit]
        apply tsum_congr
        intro n
        by_cases hn : k ≤ n <;> simp [F, hn]
      _ = ∑' n : {n : ℕ // k ≤ n}, ENNReal.ofReal
          (indexOneTail (n.val + 1) - indexOneTail (n.val + 2)) := by
        calc
          _ = ∑' n : ℕ, ({n : ℕ | k ≤ n}.indicator (fun n => ENNReal.ofReal
              (indexOneTail (n + 1) - indexOneTail (n + 2)))) n := by
            apply tsum_congr
            intro n
            by_cases hn : k ≤ n <;> simp [Set.indicator, hn, indexOneWitness_succ]
          _ = _ := (tsum_subtype (s := {n : ℕ | k ≤ n})
            (fun n => ENNReal.ofReal (indexOneTail (n + 1) - indexOneTail (n + 2)))).symm
  rw [PMF.toMeasure_apply_eq_tsum indexOneWitness (Set.Ici (k + 1)), htail,
    ← (natAddEquiv k).tsum_eq (fun n : {n : ℕ // k ≤ n} => ENNReal.ofReal
      (indexOneTail (n.val + 1) - indexOneTail (n.val + 2)))]
  simpa [natAddEquiv, Nat.add_assoc] using hdiff.symm

/-- The explicit offspring law has exactly the prescribed logarithmic tail for every `j ≥ 1`. -/
theorem indexOneWitness_tail {j : ℕ} (hj : 1 ≤ j) :
    (indexOneWitness.toMeasure (Set.Ici j)).toReal = indexOneTail j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 1 + k = k + 1 by omega, indexOneWitness_measure_Ici_succ,
    ENNReal.toReal_ofReal (witnessTail_pos _).le]

private lemma witnessWeightedDiff_sum_range (N : ℕ) :
    (∑ n ∈ Finset.range N, (((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2)))) =
      (∑ n ∈ Finset.range N, indexOneTail (n + 1)) -
        (N : ℝ) * indexOneTail (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast
      ring

private lemma witnessBoundary_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * indexOneTail (n + 1)) atTop (𝓝 0) := by
  have harg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) + Real.exp 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _
      tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun n : ℕ => Real.log (((n : ℝ) + 1) + Real.exp 1) ^ 2)
      atTop atTop := (tendsto_pow_atTop (n := 2) (by norm_num)).comp
        (Real.tendsto_log_atTop.comp harg)
  apply squeeze_zero' (Eventually.of_forall fun n =>
    mul_nonneg (Nat.cast_nonneg n) (witnessTail_pos (n + 1)).le)
    (Eventually.of_forall fun n => ?_) hden.inv_tendsto_atTop
  have hlog : 0 < Real.log (((n : ℝ) + 1) + Real.exp 1) :=
    witness_shiftedLog_pos (by positivity)
  calc
    (n : ℝ) * indexOneTail (n + 1) ≤
        ((n : ℝ) + 1) * indexOneTail (n + 1) := by
      nlinarith [witnessTail_pos (n + 1)]
    _ = (Real.log (((n : ℝ) + 1) + Real.exp 1) ^ 2)⁻¹ := by
      simp only [indexOneTail, Nat.succ_ne_zero, ↓reduceIte]
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
      rw [hcast]
      field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, hlog.ne']

private lemma witnessWeightedDiff_hasSum :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2)))
      (∑' n : ℕ, indexOneTail (n + 1)) := by
  have hsum := ((summable_nat_add_iff (f := indexOneTail) 1).mpr
    witnessTail_summable).hasSum.tendsto_sum_nat
  have hsub := hsum.sub witnessBoundary_tendsto
  have hpartial : Tendsto (fun N : ℕ =>
      ∑ n ∈ Finset.range N, (((n : ℝ) + 1) *
        (indexOneTail (n + 1) - indexOneTail (n + 2)))) atTop
      (𝓝 (∑' n : ℕ, indexOneTail (n + 1))) := by
    convert hsub using 1
    · exact funext fun N => witnessWeightedDiff_sum_range N
    · simp
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2)) := by
    intro n
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (witnessTail_antitone (by omega)))
  exact (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 hpartial

private lemma indexOneWitness_mean_ne_top_aux :
    ∑' n : ℕ, (n : ℝ≥0∞) * indexOneWitness n = ∑' n : ℕ,
      ((n + 1 : ℕ) : ℝ≥0∞) * indexOneWitness (n + 1) := by
  calc
    _ = (0 : ℝ≥0∞) * indexOneWitness 0 +
        ∑' n : ℕ, if n = 0 then 0 else (n : ℝ≥0∞) * indexOneWitness n :=
      (by simpa only [Nat.cast_zero] using
        (ENNReal.summable.tsum_eq_add_tsum_ite' (f := fun n : ℕ =>
          (n : ℝ≥0∞) * indexOneWitness n) 0))
    _ = ∑' n : ℕ, if n = 0 then 0 else (n : ℝ≥0∞) * indexOneWitness n := by simp
    _ = _ := (tsum_nat_succ_eq_tsum_ne_zero
      (fun n : ℕ => (n : ℝ≥0∞) * indexOneWitness n)).symm

/-- The explicit offspring law has finite mean. -/
theorem indexOneWitness_mean_ne_top :
    ∑' j : ℕ, (j : ℝ≥0∞) * indexOneWitness j ≠ ∞ := by
  rw [indexOneWitness_mean_ne_top_aux]
  have hweighted : ∑' n : ℕ, ((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2)) =
      ∑' n : ℕ, indexOneTail (n + 1) := witnessWeightedDiff_hasSum.tsum_eq
  have hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2))) := witnessWeightedDiff_hasSum.summable
  have hnn : ∀ n : ℕ, 0 ≤ ((n : ℝ) + 1) *
      (indexOneTail (n + 1) - indexOneTail (n + 2)) := by
    intro n
    exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (witnessTail_antitone (by omega)))
  have henn := ENNReal.ofReal_tsum_of_nonneg hnn hsum
  have hpoint : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) * indexOneWitness (n + 1)) =
      ∑' n : ℕ, ENNReal.ofReal (((n : ℝ) + 1) *
        (indexOneTail (n + 1) - indexOneTail (n + 2))) := by
    apply tsum_congr
    intro n
    rw [indexOneWitness_succ]
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [show ((n + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) + 1) by
      rw [ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ (n : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1)]
      simp [ENNReal.ofReal_natCast], ← ENNReal.ofReal_mul hn]
  rw [hpoint, ← henn, hweighted]
  exact ENNReal.ofReal_ne_top

private lemma indexOneWitness_tail_rpow {j : ℕ} (hj : 1 ≤ j) :
    (indexOneWitness.toMeasure (Set.Ici j)).toReal =
      (j : ℝ) ^ (-(1 : ℝ)) * indexOneLogScale j := by
  simp only [indexOneWitness_tail hj, indexOneTail, show j ≠ 0 by omega, ↓reduceIte,
    indexOneLogScale, Real.rpow_neg_one]
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  field_simp [(witness_shiftedLog_pos hjpos).ne', hjpos.ne']

/-- The step law of the explicit offspring law satisfies the index-one hypotheses. -/
theorem indexOneWitness_isIndexOneStepLaw : IsIndexOneStepLaw (stepLaw indexOneWitness) := by
  apply isIndexOneStepLaw_stepLaw indexOneWitness_mean_ne_top
  have htail := isRegVaryAtTop_stepLaw_tail witnessLogScale_measurable
    (fun x hx => witnessLogScale_nonneg hx) witnessLogScale_slowlyVarying
    (fun j hj => indexOneWitness_tail_rpow hj)
  simpa only [neg_neg] using htail

end BGW.StableTrees.IndexOne
