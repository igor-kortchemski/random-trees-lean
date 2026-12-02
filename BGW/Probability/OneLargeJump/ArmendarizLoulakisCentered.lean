/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.OneLargeJump.ArmendarizLoulakis

/-!
# Fixed-endpoint Armendáriz–Loulakis estimate with residual centre

The main interface is `al_fixed_estimate_centered`. It leaves the step law, fixed endpoint,
conditioning window `(x,x+1]`, swap-and-drop output, and bound `8 * ε` unchanged. The residual
centre `b` changes only the four local inputs: the reference window is `(x-b,x-b+1]`, the
residual-sum annulus is `A*c < |Σr-b|`, and the maximum threshold is `x-b-A*c`. The theorem does
not translate the step law or centre the fixed endpoint or conclusion. At `b = 0`, simplification
by `sub_zero` recovers the exact statement of `al_fixed_estimate`.

In `h32x`, `y` is the residual deviation from `b`, not the residual sum itself. If `s` is the
residual sum and `y = s-b`, the numerator window is `(x-s,x-s+1]`. At `m = 0`, the residual
space is the singleton `Fin 0 → ℝ`, the product factor is `1`, and tightness is
`{r | A*c < |b|}`. No positivity or nonzeroness of `m` is imposed.

The totalized real quotients retain Lean's `x/0 = 0`. As in `al_fixed_estimate`, `0 < ε < 1`
and `h26x` force the reference window and conditioning event to be non-null, so no separate
positivity premise is needed. The case `A*c < 0` is allowed syntactically but contradictory:
`htightx` has measure `1`, while `hε1` gives `ε < 1`. Then `h32x` is also vacuous; `A*c = 0`
is the boundary case.
-/

@[expose] public section

namespace BGW.Probability.OneLargeJump.ArmendarizLoulakis

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- Fixed-endpoint Armendáriz–Loulakis estimate with residual centre `b`.
Let `μ = ν^{⊗(m+1)}` on `Fin (m+1) → ℝ` and `E = {z | Σ z ∈ (x, x+1]}`. The conclusion
bounds by `8 * ε` the total variation between the law of `alSwapDrop (m+1)` under `μ[·|E]`
(a law on residual vectors `Fin m → ℝ`) and the residual product law `ν^{⊗m}`. The tightness
hypothesis `htightx` is also under `ν^{⊗m}`, with residual sum `Σ r` over `Fin m`. The
conditioning window stays `(x,x+1]`, and the reference window is `(x-b,x-b+1]`. In `h32x`,
`y` is the deviation of the residual sum from `b`. At `b = 0`, this recovers the exact
statement of `al_fixed_estimate`. -/
theorem al_fixed_estimate_centered {m : ℕ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (b ε A x c : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (h26x : |((Measure.pi fun _ : Fin (m + 1) => ν)
          {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}).toReal /
          (((m + 1 : ℕ) : ℝ) * (ν (Set.Ioc (x - b) (x - b + 1))).toReal) - 1| ≤ ε)
    (h32x : ∀ y : ℝ, |y| ≤ A * c →
      1 - (ν (Set.Ioc ((x - b) - y) ((x - b) - y + 1))).toReal /
        (ν (Set.Ioc (x - b) (x - b + 1))).toReal ≤ ε)
    (htightx : ((Measure.pi fun _ : Fin m => ν)
      {r | A * c < |∑ i, r i - b|}).toReal ≤ ε)
    (htailx : ((m + 1 : ℕ) : ℝ) * (ν (Set.Ioi (x - b - A * c))).toReal ≤ ε) :
    tvDist (((Measure.pi fun _ : Fin (m + 1) => ν)[|
        {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}]).map (alSwapDrop (m + 1)))
      (Measure.pi fun _ : Fin m => ν) ≤ 8 * ε := by
  classical
  let P : Measure (Fin (m + 1) → ℝ) := Measure.pi fun _ => ν
  let R : Measure (Fin m → ℝ) := Measure.pi fun _ => ν
  let E : Set (Fin (m + 1) → ℝ) := {z | ∑ i, z i ∈ Set.Ioc x (x + 1)}
  let G : Set (Fin m → ℝ) :=
    {r | |∑ i, r i - b| ≤ A * c ∧ ∀ j, r j ≤ x - b - A * c}
  let N : ℝ := (m + 1 : ℕ)
  let w : ℝ := (ν (Set.Ioc (x - b) (x - b + 1))).toReal
  let q : ℝ := (P E).toReal
  let ρ : ℝ := (1 - ε) / (1 + ε)
  have hsumR : Measurable (fun r : Fin m → ℝ => ∑ i, r i) :=
    Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i
  have hN : 0 < N := by positivity
  have hE : MeasurableSet E := measurableSet_Ioc.preimage
    (Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
  have hsumRb : Measurable (fun r : Fin m → ℝ => ∑ i, r i - b) :=
    hsumR.sub measurable_const
  have habsR : Measurable (fun r : Fin m → ℝ => |∑ i, r i - b|) := by
    simpa only [Real.norm_eq_abs] using hsumRb.norm
  have hG : MeasurableSet G := by
    change MeasurableSet {r : Fin m → ℝ |
      |∑ i, r i - b| ≤ A * c ∧ ∀ j, r j ≤ x - b - A * c}
    apply MeasurableSet.inter
    · exact measurableSet_le habsR measurable_const
    · exact (MeasurableSet.iInter fun j =>
          measurableSet_le (measurable_pi_apply j) (measurable_const (a := x - b - A * c))).congr
        (by ext r; simp only [Set.mem_iInter]; rfl)
  have habs := abs_le.mp h26x
  have hden : 0 < N * w := by
    by_contra h
    have hz : N * w = 0 := le_antisymm (le_of_not_gt h)
      (mul_nonneg hN.le (ENNReal.toReal_nonneg))
    rw [hz, div_zero, zero_sub, abs_neg, abs_one] at h26x
    linarith
  have hw : 0 < w := by
    have hn : w ≠ 0 := fun hw0 => by simp [hw0] at hden
    exact lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hn)
  have hq_lower : (1 - ε) * (N * w) ≤ q := by
    exact (le_div_iff₀ hden).mp (by linarith [habs.1] : 1 - ε ≤ q / (N * w))
  have hq_upper : q ≤ (1 + ε) * (N * w) := by
    have := (div_le_iff₀ hden).mp (by linarith [habs.2] : q / (N * w) ≤ 1 + ε)
    nlinarith
  have hq : 0 < q := lt_of_lt_of_le (mul_pos (sub_pos.mpr hε1) hden) hq_lower
  have hPE : P E ≠ 0 := by
    intro hzero
    change 0 < (P E).toReal at hq
    simp [hzero] at hq
  have hstrict : ∀ r ∈ G, ∀ a : ℝ, a + ∑ i, r i ∈ Set.Ioc x (x + 1) →
      ∀ j : Fin m, r j < a := by
    intro r hr a ha j
    have hsum : ∑ i, r i - b ≤ A * c := le_trans (le_abs_self _) hr.1
    have hlast : x - ∑ i, r i < a := by linarith [ha.1]
    exact lt_of_le_of_lt (hr.2 j) (by linarith)
  have hGc : R.real Gᶜ ≤ 2 * ε := by
    let U : Set (Fin m → ℝ) := {r | A * c < |∑ i, r i - b|}
    let V : Set (Fin m → ℝ) := {r | ∃ j, x - b - A * c < r j}
    have hU : MeasurableSet U := measurableSet_lt measurable_const
      habsR
    have hV : MeasurableSet V := by
      have : V = ⋃ j, {r : Fin m → ℝ | x - b - A * c < r j} := by ext r; simp [V]
      rw [this]
      exact MeasurableSet.iUnion fun j => measurableSet_lt measurable_const (measurable_pi_apply j)
    have hsub : Gᶜ ⊆ U ∪ V := by
      intro r hr
      by_cases habsr : |∑ i, r i - b| ≤ A * c
      · right
        by_contra hnot
        apply hr
        refine ⟨habsr, fun j => le_of_not_gt ?_⟩
        intro hj
        exact hnot ⟨j, hj⟩
      · exact Or.inl (lt_of_not_ge habsr)
    have hVU : V = ⋃ j, (fun r : Fin m → ℝ => r j) ⁻¹' Set.Ioi (x - b - A * c) := by
      ext r
      simp [V]
    have hVle : R.real V ≤ ((m : ℕ) : ℝ) * (ν (Set.Ioi (x - b - A * c))).toReal := by
      calc
        R.real V = R.real (⋃ j, (fun r : Fin m → ℝ => r j) ⁻¹' Set.Ioi (x - b - A * c)) :=
          congrArg _ hVU
        _ ≤ ∑ j : Fin m, R.real ((fun r : Fin m → ℝ => r j) ⁻¹'
            Set.Ioi (x - b - A * c)) := measureReal_iUnion_fintype_le
            (fun j : Fin m => (fun r : Fin m → ℝ => r j) ⁻¹' Set.Ioi (x - b - A * c))
        _ = _ := by
          have heval (j : Fin m) : R.real ((fun r : Fin m → ℝ => r j) ⁻¹'
              Set.Ioi (x - b - A * c)) = (ν (Set.Ioi (x - b - A * c))).toReal :=
            congrArg ENNReal.toReal
              ((measurePreserving_eval (μ := fun _ : Fin m => ν) j).measure_preimage
                measurableSet_Ioi.nullMeasurableSet)
          simp_rw [heval]
          simp
    calc
      R.real Gᶜ ≤ R.real (U ∪ V) := measureReal_mono hsub
      _ ≤ R.real U + R.real V := measureReal_union_le _ _
      _ ≤ ε + (m : ℝ) * (ν (Set.Ioi (x - b - A * c))).toReal :=
        add_le_add htightx
          hVle
      _ ≤ ε + ε := by
        gcongr
        have hm : (m : ℝ) ≤ m + 1 := by norm_num
        exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm)
          ENNReal.toReal_nonneg).trans htailx
      _ = 2 * ε := by ring
  have hpoint : ∀ r ∈ G, (1 - ε) * w ≤
      (ν {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)}).toReal := by
    intro r hr
    have hset : {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)} =
        Set.Ioc (x - ∑ i, r i) (x - ∑ i, r i + 1) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hset]
    have hloc := h32x (∑ i, r i - b) hr.1
    have hshift : (x - b) - (∑ i, r i - b) = x - ∑ i, r i := by ring
    rw [hshift] at hloc
    have hw' : 0 < (ν (Set.Ioc (x - b) (x - b + 1))).toReal := hw
    have hfrac : 1 - ε ≤
        (ν (Set.Ioc (x - ∑ i, r i) (x - ∑ i, r i + 1))).toReal / w := by
      linarith
    have := (le_div_iff₀ hw).mp hfrac
    change (1 - ε) * w ≤ _ at this
    exact this
  have hint : ∀ B : Set (Fin m → ℝ), MeasurableSet B →
      (1 - ε) * w * R.real (B ∩ G) ≤ (P (alEndSet m B G x)).toReal := by
    intro B hB
    rw [al_endSet_integral ν hB hG x]
    have hS : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.2 ∈ B ∩ G ∧
        p.1 + ∑ i, p.2 i ∈ Set.Ioc x (x + 1)} := by
      apply MeasurableSet.inter
      · exact (hB.inter hG).preimage measurable_snd
      · apply measurableSet_Ioc.preimage
        exact measurable_fst.add (hsumR.comp measurable_snd)
    have hf : Integrable (fun r => ((B ∩ G).indicator
        (fun r => ν {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)}) r).toReal) R := by
      refine Integrable.of_bound (f := fun r => ((B ∩ G).indicator
        (fun r => ν {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)}) r).toReal) ?_ 1 ?_
      · have heq : (fun r => ((B ∩ G).indicator
            (fun r => ν {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)}) r).toReal) =
            (B ∩ G).indicator (fun r => (ν ((fun a => (a, r)) ⁻¹'
              {p : ℝ × (Fin m → ℝ) | p.2 ∈ B ∩ G ∧
                p.1 + ∑ i, p.2 i ∈ Set.Ioc x (x + 1)})).toReal) := by
          funext r
          by_cases hrB : r ∈ B <;> by_cases hrG : r ∈ G <;> simp [hrB, hrG]
        rw [heq]
        exact ((measurable_measure_prodMk_right hS).ennreal_toReal.indicator
          (hB.inter hG)).aemeasurable.aestronglyMeasurable
      · filter_upwards [] with r
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        by_cases hr : r ∈ B ∩ G
        · simp only [Set.indicator_of_mem hr]
          exact measureReal_le_one
        · simp [hr]
    have hg : Integrable ((B ∩ G).indicator (fun _ : Fin m → ℝ => (1 - ε) * w)) R :=
      (integrable_const _).indicator (hB.inter hG)
    have hle : (B ∩ G).indicator (fun _ : Fin m → ℝ => (1 - ε) * w) ≤
        fun r => ((B ∩ G).indicator
          (fun r => ν {a : ℝ | a + ∑ i, r i ∈ Set.Ioc x (x + 1)}) r).toReal := by
      intro r
      by_cases hr : r ∈ B ∩ G
      · simp only [Set.indicator_of_mem hr]
        exact hpoint r hr.2
      · simp [hr]
    calc
      (1 - ε) * w * R.real (B ∩ G) =
          ∫ r, (B ∩ G).indicator (fun _ : Fin m → ℝ => (1 - ε) * w) r ∂R := by
        rw [integral_indicator_const _ (hB.inter hG), smul_eq_mul]
        ring
      _ ≤ _ := integral_mono hg hf hle
  have hraw : ∀ B : Set (Fin m → ℝ), MeasurableSet B →
      N * ((1 - ε) * w * R.real (B ∩ G)) ≤ (P {z | alSwapDrop (m + 1) z ∈ B ∧
        ∑ i, z i ∈ Set.Ioc x (x + 1)}).toReal := by
    intro B hB
    have hlastB : alCell (Fin.last m) B G x = alEndSet m B G x := by
      apply al_cell_last_eq_endSet
      intro r hr
      exact hstrict r hr.2
    have hcell : (1 - ε) * w * R.real (B ∩ G) ≤
        (P (alCell (Fin.last m) B G x)).toReal := by
      rw [hlastB]
      exact hint B hB
    exact (mul_le_mul_of_nonneg_left hcell (Nat.cast_nonneg _)).trans
      (by simpa [N, P] using al_cells_le_map_event ν hB hG x)
  let η : ℝ := 1 - ρ + ρ * R.real Gᶜ
  let _ : IsProbabilityMeasure P[|E] := cond_isProbabilityMeasure hPE
  let Q : Measure (Fin m → ℝ) := (P[|E]).map (alSwapDrop (m + 1))
  have hρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by linarith)
  have hρ1 : ρ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hstrong : ∀ B : Set (Fin m → ℝ), MeasurableSet B →
      ρ * R.real B - ρ * R.real Gᶜ ≤ Q.real B := by
    intro B hB
    have hsplit : R.real (B ∩ G) + R.real (B \ G) = R.real B :=
      measureReal_inter_add_sdiff hG
    have hdiff : R.real (B \ G) ≤ R.real Gᶜ := measureReal_mono (by intro z hz; exact hz.2)
    have hnorm : ρ * R.real (B ∩ G) ≤ Q.real B := by
      have hQ : Q.real B = q⁻¹ * (P {z | alSwapDrop (m + 1) z ∈ B ∧
          ∑ i, z i ∈ Set.Ioc x (x + 1)}).toReal := by
        rw [show Q.real B = ((P[|E]).map (alSwapDrop (m + 1)) B).toReal from rfl]
        rw [Measure.map_apply (al_alSwapDrop_measurable _) hB]
        rw [cond_apply hE]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
        congr 2
        apply congrArg (fun s : Set (Fin (m + 1) → ℝ) => P s)
        ext z
        simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
        tauto
      rw [hQ]
      calc
        ρ * R.real (B ∩ G) = ((1 + ε) * (N * w))⁻¹ *
            (N * ((1 - ε) * w * R.real (B ∩ G))) := by
          dsimp [ρ]
          field_simp [ne_of_gt hN, ne_of_gt hw]
        _ ≤ q⁻¹ * (N * ((1 - ε) * w * R.real (B ∩ G))) := by
          apply mul_le_mul (inv_anti₀ hq hq_upper) le_rfl
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
              (mul_nonneg (by linarith) hw.le) (measureReal_nonneg))) (inv_nonneg.mpr hq.le)
        _ ≤ q⁻¹ * (P {z | alSwapDrop (m + 1) z ∈ B ∧
          ∑ i, z i ∈ Set.Ioc x (x + 1)}).toReal :=
          mul_le_mul_of_nonneg_left (hraw B hB) (inv_nonneg.mpr hq.le)
    have hdecomp : R.real (B ∩ G) = R.real B - R.real (B \ G) := by linarith
    have hdiff' := mul_le_mul_of_nonneg_left hdiff hρ0
    rw [hdecomp] at hnorm
    nlinarith
  have hweak : ∀ B : Set (Fin m → ℝ), MeasurableSet B → R.real B - Q.real B ≤ η := by
    intro B hB
    have hs := hstrong B hB
    have hB1 : R.real B ≤ 1 := measureReal_le_one
    have hr := mul_le_mul_of_nonneg_left hB1 (sub_nonneg.mpr hρ1)
    dsimp [η]
    nlinarith
  have hset : ∀ B : Set (Fin m → ℝ), MeasurableSet B → |Q.real B - R.real B| ≤ η := by
    intro B hB
    rw [abs_le]
    constructor
    · have := hweak B hB
      linarith
    · have hc := hweak Bᶜ hB.compl
      have hQc : Q.real Bᶜ = 1 - Q.real B := probReal_compl_eq_one_sub hB
      have hRc : R.real Bᶜ = 1 - R.real B := probReal_compl_eq_one_sub hB
      linarith
  have htv : tvDist Q R ≤ 2 * η :=
    BGW.Probability.TotalVariation.tvDist_le_of_forall_set_prob Q R η hset
  have hρε : 1 - ρ ≤ 2 * ε := by
    dsimp [ρ]
    have he' : 0 < 1 + ε := by linarith
    rw [show 1 - (1 - ε) / (1 + ε) = (2 * ε) / (1 + ε) by field_simp; ring]
    exact (div_le_iff₀ he').mpr (by nlinarith)
  have hGρη : ρ * R.real Gᶜ ≤ 2 * ε := by
    calc
      ρ * R.real Gᶜ ≤ ρ * (2 * ε) := mul_le_mul_of_nonneg_left hGc hρ0
      _ ≤ 1 * (2 * ε) := mul_le_mul_of_nonneg_right hρ1 (by linarith)
      _ = 2 * ε := one_mul _
  calc
    tvDist Q R ≤ 2 * η := htv
    _ ≤ 2 * (2 * ε + 2 * ε) := by dsimp [η]; nlinarith
    _ = 8 * ε := by ring

end BGW.Probability.OneLargeJump.ArmendarizLoulakis
