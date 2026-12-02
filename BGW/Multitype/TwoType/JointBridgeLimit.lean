/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JointBridgeLimitCoreAux
import all BGW.Multitype.TwoType.JointBridgeLimitCoreAux
import BGW.Multitype.TwoType.JointBridgeLimitAux
import BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux
import BGW.Probability.Rounding
import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Ordinary joint two-coordinate bridge limit

Joint limits on vector-valued J1 in [FerayKortchemski2018] and the residual and
clock limits in [FerayKortchemski2018Corrigendum], Lemmas 4.12 and 4.13 and Corollary 4.14. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType
open BGW.Skorokhod
open BGW.Probability.BridgeConvergence
open BGW.ContinuumTrees.BrownianD
open BGW.Probability.WeightedBridge (normalizer)
open JointBridgeLimitAux JointBridgeLimitPrefixAux
open BGW.Probability.WeightedBridge (Bridge)

private theorem movingWalkPath_eval (j m : ℕ) (d : ℝ) (x : ℕ → ℕ)
    (t : Icc (0 : ℝ) 1) :
    movingWalkPath j d m x t =
      (↑(∑ i ∈ Finset.range ⌊(m : ℝ) * (t : ℝ)⌋₊, x i) -
        (j : ℝ) * (t : ℝ)) / d := by
  simp only [movingWalkPath, driftPath, linearPath, realStepPath_apply,
    BGW.Probability.RealWalk.partialSum, ofContinuous, coe_mk, ContinuousMap.coe_mk,
    Nat.cast_sum]
  rw [sub_div, div_mul_eq_mul_div]

private theorem grouped_terminal_eval {N A : ℕ} {Db Dc : ℝ}
    (hN : 0 < N) (hA : 0 < A) (hDb : Db ≠ 0)
    (b : Bridge N A) (c : Bridge A (N - 1)) (t : Icc (0 : ℝ) 1) :
    let x := groupedPairIncrements (extendIncrements b.val, extendIncrements c.val)
    let H := movingWalkPath A Db N (extendIncrements b.val)
    let W := movingWalkPath (N - 1) Dc A (extendIncrements c.val)
    let m := ⌊(N : ℝ) * (t : ℝ)⌋₊
    ∃ q : Icc (0 : ℝ) 1,
      (q : ℝ) - (t : ℝ) = Db / A * H t ∧
      residualCenteredPath N A Db Dc x t =
        W q + ((N : ℝ) * (t : ℝ) - m - (q : ℝ)) / Dc := by
  dsimp only
  let m := ⌊(N : ℝ) * (t : ℝ)⌋₊
  let Hm := ∑ i ∈ Finset.range m, extendIncrements b.val i
  have hm : m ≤ N := by
    dsimp [m]
    simpa using Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (Nat.cast_nonneg N))
  have hsum : ∑ i ∈ Finset.range N, extendIncrements b.val i = A := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [extendIncrements] using b.property
  have hHm : Hm ≤ A := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) (by simp)
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  let q : Icc (0 : ℝ) 1 := ⟨(Hm : ℝ) / A, by positivity,
    (div_le_one hAr).2 (by exact_mod_cast hHm)⟩
  have hfloor : ⌊(A : ℝ) * (q : ℝ)⌋₊ = Hm := by
    change ⌊(A : ℝ) * ((Hm : ℝ) / A)⌋₊ = Hm
    rw [show (A : ℝ) * ((Hm : ℝ) / A) = Hm by field_simp, Nat.floor_natCast]
  have hgroup :
      (∑ i ∈ Finset.range m,
        (groupedPairIncrements (extendIncrements b.val, extendIncrements c.val) i).2) =
      ∑ j ∈ Finset.range Hm, extendIncrements c.val j :=
    sum_consecutive_blocks (extendIncrements b.val) (extendIncrements c.val) m
  refine ⟨q, ?_, ?_⟩
  · rw [movingWalkPath_eval]
    change (Hm : ℝ) / A - (t : ℝ) = Db / A * (((Hm : ℝ) - A * (t : ℝ)) / Db)
    field_simp
  · have hNsub : ((N - 1 : ℕ) : ℝ) = N - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have he := congrArg Prod.snd (joint_eval_sums N A Db Dc
      (groupedPairIncrements (extendIncrements b.val, extendIncrements c.val)) t)
    change residualCenteredPath N A Db Dc
        (groupedPairIncrements (extendIncrements b.val, extendIncrements c.val)) t =
      (↑(∑ i ∈ Finset.range m, (groupedPairIncrements
        (extendIncrements b.val, extendIncrements c.val) i).2) - m) / Dc -
        (N / (A : ℝ) * Db * ((Hm : ℝ) / Db - A / Db * (t : ℝ))) / Dc at he
    rw [he, hgroup, movingWalkPath_eval, hfloor, hNsub]
    change _ = (_ - ((N : ℝ) - 1) * ((Hm : ℝ) / A)) / Dc +
      ((N : ℝ) * (t : ℝ) - m - (Hm : ℝ) / A) / Dc
    by_cases hDc : Dc = 0
    · simp [hDc]
    · field_simp
      ring

private theorem scalar_bridge_law_congr {n j : ℕ} {v w : ℕ → ℝ≥0} (h : v = w)
    (hv : 0 < normalizer v n j) (hw : 0 < normalizer w n j) :
    BGW.Probability.WeightedBridge.law v n j hv =
      BGW.Probability.WeightedBridge.law w n j hw := by
  subst w
  rfl

private theorem grouped_terminal_mass (μ ν : PMF ℕ) (N A : ℕ) (Db Dc : ℝ)
    (hN : 0 < N) (hA : 0 < A) (hDb : 0 < Db)
    (w : VertexType → ℕ → ℝ≥0)
    (hw : w .even = stepWeights μ ∧ w .odd = stepWeights ν)
    (hp : 0 < twoCoordinateNormalizer w N A (N - 1))
    (hb : 0 < normalizer (stepWeights μ) N A)
    (hc : 0 < normalizer (stepWeights ν) A (N - 1))
    {δ δb δw ε : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hδb : δb ∈ Ioo (0 : ℝ) 1)
    (hδw : δw ∈ Ioo (0 : ℝ) 1)
    (hwidth : δ ≤ δb) (hclock : δ + Db / A * ε ≤ δw)
    (herror : Dc⁻¹ ≤ ε / 2) (hDc : 0 < Dc) :
    let P := jointBridgeLaw (fun _ => w) (fun _ => N) (fun _ => A)
      (fun _ => Db) (fun _ => Dc) 0 hN hp
    let H := (movingBridgeLaw μ (fun _ => A) (fun _ => Db) N hb : Measure (D 1 ℝ))
    let W := (movingBridgeLaw ν (fun _ => N - 1) (fun _ => Dc) A hc : Measure (D 1 ℝ))
    ((P.map pairFst : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) ≤
      H (windowExceed (1 - δb) ε)) ∧
    ((P.map pairSnd : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) ≤
      H (windowExceed (1 - δb) ε) + W (windowExceed (1 - δw) (ε / 2))) := by
  let B := Bridge N A
  let C := Bridge A (N - 1)
  let _ : MeasurableSpace B := ⊤
  let _ : MeasurableSpace C := ⊤
  let _ : MeasurableSpace (B × C) := ⊤
  let p : PMF B := BGW.Probability.WeightedBridge.law (stepWeights μ) N A hb
  let r : PMF C := BGW.Probability.WeightedBridge.law (stepWeights ν) A (N - 1) hc
  let L : PMF (B × C) := p.bind (fun b => r.map (Prod.mk b))
  let g (z : B × C) :=
    groupedPairIncrements (extendIncrements z.1.val, extendIncrements z.2.val)
  let H (b : B) := movingWalkPath A Db N (extendIncrements b.val)
  let W (c : C) := movingWalkPath (N - 1) Dc A (extendIncrements c.val)
  let J := jointCenteredPath N A Db Dc
  have hL : L.map g = (twoCoordinateLaw w N A (N - 1) hp).map extendTwoCoordinateIncrements := by
    rw [twoCoordinateLaw_map_extend_eq_grouped_scalar_bridges w N A (N - 1) hp
      (hw.1.symm ▸ hb) (hw.2.symm ▸ hc)]
    simp only [L, PMF.map_bind, PMF.map_comp, p, r, g]
    congr 1
    · exact scalar_bridge_law_congr hw.1.symm _ _
    · funext b
      exact congrArg (PMF.map _) (scalar_bridge_law_congr hw.2.symm _ _)
  have hfst : L.map Prod.fst = p := by
    simp only [L, PMF.map_bind, PMF.map_comp]
    change (p.bind fun b => r.map (Function.const C b)) = p
    simp
  have hsnd : L.map Prod.snd = r := by
    simp only [L, PMF.map_bind, PMF.map_comp]
    change (p.bind fun _ => r.map id) = r
    rw [PMF.map_id, PMF.bind_const]
  have hJ (f : D 1 (ℝ × ℝ) → D 1 ℝ) (hf : Measurable f) :
      ((jointBridgeLaw (fun _ => w) (fun _ => N) (fun _ => A)
        (fun _ => Db) (fun _ => Dc) 0 hN hp).map f : Measure (D 1 ℝ)) =
        L.toMeasure.map (f ∘ J ∘ g) := by
    let _ : MeasurableSpace (TwoCoordinateBridge N A (N - 1)) := ⊤
    have hj : Measurable J := measurable_jointCenteredPath _ _ _ _
    have he : Measurable (extendTwoCoordinateIncrements (N := N) (A := A) (B := N - 1)) :=
      Measurable.of_discrete
    rw [ProbabilityMeasure.toMeasure_map, jointBridgeLaw_eq_map]
    change Measure.map f (Measure.map (J ∘ extendTwoCoordinateIncrements)
      (twoCoordinateLaw w N A (N - 1) hp).toMeasure) = _
    rw [← Measure.map_map hj he, PMF.toMeasure_map _ _ he, ← hL,
      ← PMF.toMeasure_map _ _ (Measurable.of_discrete (f := g)),
      Measure.map_map hj Measurable.of_discrete, Measure.map_map hf Measurable.of_discrete]
  let E := windowExceed (T := 1) (1 - δ) ε
  let F := windowExceed (T := 1) (1 - δb) ε
  let G := windowExceed (T := 1) (1 - δw) (ε / 2)
  have hE : MeasurableSet E :=
    measurableSet_windowExceed (by linarith [hδ.2]) (by linarith [hδ.1])
  have hF : MeasurableSet F :=
    measurableSet_windowExceed (by linarith [hδb.2]) (by linarith [hδb.1])
  have hG : MeasurableSet G :=
    measurableSet_windowExceed (by linarith [hδw.2]) (by linarith [hδw.1])
  have hmassH :
      L.toMeasure ((H ∘ Prod.fst) ⁻¹' F) =
        (movingBridgeLaw μ (fun _ => A) (fun _ => Db) N hb : Measure (D 1 ℝ)) F := by
    change _ = (p.toMeasure.map H) F
    rw [Measure.map_apply Measurable.of_discrete hF, ← hfst,
      PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
        (Measurable.of_discrete hF)]
    rfl
  have hmassW :
      L.toMeasure ((W ∘ Prod.snd) ⁻¹' G) =
        (movingBridgeLaw ν (fun _ => N - 1) (fun _ => Dc) A hc : Measure (D 1 ℝ)) G := by
    change _ = (r.toMeasure.map W) G
    rw [Measure.map_apply Measurable.of_discrete hG, ← hsnd,
      PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
        (Measurable.of_discrete hG)]
    rfl
  let P := jointBridgeLaw (fun _ => w) (fun _ => N) (fun _ => A)
    (fun _ => Db) (fun _ => Dc) 0 hN hp
  let HM := (movingBridgeLaw μ (fun _ => A) (fun _ => Db) N hb : Measure (D 1 ℝ))
  let WM := (movingBridgeLaw ν (fun _ => N - 1) (fun _ => Dc) A hc : Measure (D 1 ℝ))
  change ((P.map pairFst : Measure (D 1 ℝ)) E ≤ HM F) ∧
    ((P.map pairSnd : Measure (D 1 ℝ)) E ≤ HM F + WM G)
  dsimp only [P, HM, WM]
  constructor
  · rw [hJ pairFst (D.measurable_postcomp _), Measure.map_apply Measurable.of_discrete hE,
      ← hmassH]
    exact measure_mono fun z ⟨t, ht, hex⟩ => ⟨t, by linarith, hex⟩
  · rw [hJ pairSnd (D.measurable_postcomp _), Measure.map_apply Measurable.of_discrete hE,
      ← hmassH, ← hmassW]
    refine le_trans (measure_mono (t := (H ∘ Prod.fst) ⁻¹' F ∪ (W ∘ Prod.snd) ⁻¹' G) ?_)
      (measure_union_le _ _)
    intro z hz
    by_cases hzH : H z.1 ∈ F
    · exact Or.inl hzH
    · right
      obtain ⟨t, ht, hex⟩ := hz
      have habs : |H z.1 t| ≤ ε :=
        le_of_not_gt fun hh => hzH ⟨t, by linarith, hh⟩
      obtain ⟨q, hq, hR⟩ := grouped_terminal_eval (Dc := Dc) hN hA hDb.ne' z.1 z.2 t
      change (q : ℝ) - (t : ℝ) = Db / A * H z.1 t at hq
      have hq' : 1 - δw ≤ (q : ℝ) := by
        have hh := mul_le_mul_of_nonneg_left (neg_abs_le (H z.1 t))
          (div_nonneg hDb.le (Nat.cast_nonneg A))
        have hh' := mul_le_mul_of_nonneg_left (neg_le_neg habs)
          (div_nonneg hDb.le (Nat.cast_nonneg A))
        rw [mul_neg] at hh'
        linarith
      refine ⟨q, hq', ?_⟩
      change ε < |residualCenteredPath N A Db Dc (g z) t| at hex
      change residualCenteredPath N A Db Dc (g z) t = _ at hR
      rw [hR] at hex
      have hm₀ : (0 : ℝ) ≤ (N : ℝ) * (t : ℝ) :=
        mul_nonneg (Nat.cast_nonneg N) t.property.1
      have hm₁ := Nat.floor_le hm₀
      have hm₂ := Nat.lt_floor_add_one ((N : ℝ) * (t : ℝ))
      have hgrid : |(N : ℝ) * (t : ℝ) - ⌊(N : ℝ) * (t : ℝ)⌋₊ - (q : ℝ)| ≤ 1 :=
        abs_le.2 ⟨by linarith [q.property.2], by linarith [q.property.1]⟩
      have herr := (div_le_div_of_nonneg_right hgrid hDc.le).trans
        (show 1 / Dc ≤ ε / 2 by simpa only [one_div] using herror)
      have htriangle := abs_add_le (W z.2 q)
        (((N : ℝ) * (t : ℝ) - ⌊(N : ℝ) * (t : ℝ)⌋₊ - (q : ℝ)) / Dc)
      rw [abs_div, abs_of_pos hDc] at htriangle
      change ε / 2 < |W z.2 q|
      change ε < |W z.2 q + _| at hex
      linarith

/-- On positive ordinary cells, terminal control of the endpoint-centred black and white scalar
bridges gives both projected joint terminal controls with one shared terminal width `δ` for each
`ε, η > 0`. The correction from grouping white steps is asymptotically negligible, and the black
terminal control transports the white time window. A client obtains `hHterminal` and `hRterminal`
for `jointBridgeLaw_tendsto` by specializing the shared-width conclusion and projecting the first or
second conjunct under the eventual filter. -/
theorem jointBridgeLaw_terminalWindow (μ ν : ℕ → PMF ℕ)
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hw : ∀ n, w n .even = stepWeights (μ n) ∧ w n .odd = stepWeights (ν n))
    (hA : ∀ᶠ n in atTop, 0 < A n) (hDb : ∀ᶠ n in atTop, 0 < Dbullet n)
    (hDc : Tendsto Dcirc atTop atTop)
    (hDbA : Tendsto (fun n => Dbullet n / (A n : ℝ)) atTop (𝓝 0))
    (hHscalar : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (movingBridgeLaw (μ n) (fun _ => A n) (fun _ => Dbullet n) (N n)
          (by
            have hp := hpos n
            rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2] at hp
            exact pos_of_mul_pos_left hp (zero_le)) : Measure (D 1 ℝ))
          (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hRscalar : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (movingBridgeLaw (ν n) (fun _ => N n - 1) (fun _ => Dcirc n) (A n)
          (by
            have hp := hpos n
            rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2] at hp
            exact pos_of_mul_pos_right hp (zero_le)) : Measure (D 1 ℝ))
          (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        (((jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairFst :
          Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) ∧
        ((jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairSnd :
          Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  intro ε η hε hη
  obtain ⟨δb, hδb, hb⟩ := hHscalar hε (half_pos hη)
  obtain ⟨δw, hδw, hc⟩ := hRscalar (half_pos hε) (half_pos hη)
  let δ := min δb (δw / 2)
  have hδ : δ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hδb.1 (half_pos hδw.1), (min_le_left _ _).trans_lt hδb.2⟩
  have hclock : ∀ᶠ n in atTop, Dbullet n / (A n : ℝ) * ε < δw / 2 := by
    have ht := hDbA.mul_const ε
    rw [zero_mul] at ht
    exact ht.eventually (gt_mem_nhds (half_pos hδw.1))
  have hinv : ∀ᶠ n in atTop, (Dcirc n)⁻¹ < ε / 2 :=
    (tendsto_inv_atTop_zero.comp hDc).eventually (gt_mem_nhds (half_pos hε))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hb, hc, hA, hDb, hDc.eventually_ge_atTop 1, hclock, hinv] with n
    hB hW ha hdb hdc hclk hi
  have hp := hpos n
  rw [twoCoordinateNormalizer_eq_mul, (hw n).1, (hw n).2] at hp
  have hbl := pos_of_mul_pos_left hp (zero_le)
  have hwh := pos_of_mul_pos_right hp (zero_le)
  have hwidth : δ + Dbullet n / (A n : ℝ) * ε ≤ δw := by
    have hh : δ ≤ δw / 2 := min_le_right _ _
    linarith
  obtain ⟨h₁, h₂⟩ := grouped_terminal_mass (μ n) (ν n) (N n) (A n) (Dbullet n)
    (Dcirc n) (hN n) ha hdb (w n) (hw n) (hpos n) hbl hwh hδ hδb hδw
    (min_le_left _ _) hwidth hi.le (zero_lt_one.trans_le hdc)
  refine ⟨h₁.trans_lt (hB.trans_le (ENNReal.ofReal_le_ofReal (by linarith))),
    h₂.trans_lt ?_⟩
  convert ENNReal.add_lt_add hB hW using 1
  rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]

/-- Generic form of the joint bridge limit in [FerayKortchemski2018], Lemma 4.13.
The scalar LLTs give convergence of the suffix-normalizer ratios along coupled walk prefixes.
Fatou's lemma and normalization give weak convergence of the conditioned prefixes. The two
terminal controls extend this limit to the closed interval. -/
theorem jointBridgeLaw_tendsto (μ ν : ℕ → PMF ℕ)
    (w : ℕ → VertexType → ℕ → ℝ≥0) (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hw : ∀ n, w n .even = stepWeights (μ n) ∧ w n .odd = stepWeights (ν n))
    (hNinf : Tendsto N atTop atTop) (hA : ∀ᶠ n in atTop, 0 < A n)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n) (hDc : Tendsto Dcirc atTop atTop)
    (hDbA : Tendsto (fun n => Dbullet n / (A n : ℝ)) atTop (𝓝 0))
    (hmeshB : Tendsto (fun n => (A n : ℝ) / (N n * Dbullet n)) atTop (𝓝 0))
    (hWalk : Tendsto (jointWalkLaw μ ν N A Dbullet Dcirc) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map
        (fun p => pairedPath p.1 p.2))))
    (hlltB : UniformRowNormalizerGaussianLLT μ N (fun n => (A n : ℝ) / N n) Dbullet)
    (hlltW : UniformRowNormalizerGaussianLLT ν A (fun n => (N n : ℝ) / A n) Dcirc)
    (hHterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        ((jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairFst :
          Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hRterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
        ((jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)).map pairSnd :
          Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))) := by
  let pair {T : ℝ} (p : D T ℝ × D T ℝ) := pairedPath p.1 p.2
  have hm (T : ℝ) : Measurable (pair (T := T)) := measurable_pairedPath
  have he (T : ℝ) (p : D T ℝ × D T ℝ) (t : Set.Icc (0 : ℝ) T) :
      pair p t = (p.1 t, p.2 t) := rfl
  let U := jointWalkLaw μ ν N A Dbullet Dcirc
  let B n := jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)
  let Q := ((wienerD 1 1).prod (wienerD 1 1)).map (pair (T := 1))
  let L := ((bridgeD 1).prod (bridgeD 1)).map (pair (T := 1))
  have hDc₀ := hDc.eventually_ge_atTop 1
  apply tendsto_of_jointPrefixLaw_tendsto B L
  · intro a ha
    have ha₁ : (a : ℝ) < 1 := by exact_mod_cast ha.2
    let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ) ha₁.le
    let m (n : ℕ) := ⌊(N n : ℝ) * (a : ℝ)⌋₊
    let F n (p : Fin (m n) → ℕ × ℕ) :=
      cut (jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) (extendPair p))
    let G n := Set.range (F n)
    let e : Set.Icc 0 (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
    let ρ n x := ENNReal.ofReal (jointBridgePrefixDensity (w n) (N n) (A n)
      (Dbullet n) (Dcirc n) a x)
    let v (x : D (a : ℝ) (ℝ × ℝ)) := ENNReal.ofReal (gaussianPairDensity a (x e))
    have hc : Measurable cut := measurable_restrict_of_nonneg a.coe_nonneg ha₁.le
    have hp : Tendsto (fun n => jointPrefixLaw (U n) a ha.2.le) atTop
        (𝓝 (jointPrefixLaw Q a ha.2.le)) :=
      BGW.Probability.tendsto_map_of_ae_continuousAt hWalk (fun _ => hc.aemeasurable)
        (ae_continuousAt_pair_restrict a.coe_nonneg ha₁.le pair (hm _) (he _))
    have hv : Measurable v := by
      have hp : Measurable (fun x : ℝ => prefixDensity 1 a x) := by fun_prop [prefixDensity]
      exact ENNReal.measurable_ofReal.comp ((hp.comp (measurable_eval e).fst).mul
        (hp.comp (measurable_eval e).snd))
    have hG (n : ℕ) : MeasurableSet (G n) := (Set.countable_range _).measurableSet
    refine tendsto_density_on hp ρ v (fun n => ENNReal.measurable_ofReal.comp
      (measurable_jointBridgePrefixDensity _ _ _ _ _ _)) hv ?_
      (paired_gaussian_density ha.2 pair hm he) G hG ?_ ?_
    · filter_upwards [hDb, hDc₀] with n hb hc
      exact jointPrefixLaw_bridge_eq_withDensity μ ν w N A Dbullet Dcirc n (hN n) (hpos n)
        (hw n) hb.ne' (zero_lt_one.trans_le hc).ne' a ha.2.le
    · intro n
      simp only [jointPrefixLaw, U, jointWalkLaw, ProbabilityMeasure.toMeasure_map]
      rw [Measure.map_map hc (measurable_jointCenteredPath _ _ _ _)]
      apply (ae_map_iff (hc.comp (measurable_jointCenteredPath _ _ _ _)).aemeasurable (hG n)).mpr
      exact Eventually.of_forall fun x => ⟨prefixVector (m n) x,
        joint_prefix_dep _ _ _ _ a ha.2.le _ _ fun i hi =>
          extendPair_apply (prefixVector (m n) x) hi⟩
    · intro x y hx hmem
      choose p hp using hmem
      let H n := ∑ i ∈ Finset.range (m n), (extendPair (p n) i).1
      let J n := ∑ i ∈ Finset.range (m n), (extendPair (p n) i).2
      have hgrid : ∀ᶠ n in atTop,
          (a : ℝ) * A n + Dbullet n * (x n e).1 = H n ∧
          (m n : ℝ) + (N n : ℝ) / A n * Dbullet n * (x n e).1 +
            Dcirc n * (x n e).2 = J n := by
        filter_upwards [hDb, hDc₀] with n hb hc
        rw [← hp n]
        exact joint_prefix_sums (N n) (A n) (Dbullet n) (Dcirc n) hb.ne'
          (zero_lt_one.trans_le hc).ne' (extendPair (p n)) ⟨a, a.coe_nonneg, ha₁.le⟩
      have hq := (lipschitzWith_one_eval_right (E := ℝ × ℝ)
        a.coe_nonneg).continuous.continuousAt.tendsto.comp hx
      have ht := tendsto_suffix_ratio μ ν N A Dbullet Dcirc hN hNinf hA hDb hDc hDbA
        hmeshB hlltB hlltW a.coe_nonneg ha₁ hq H J hgrid
      apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr'
      filter_upwards [hgrid] with n hn
      have hmn : ⌊(N n : ℝ) * (a : ℝ)⌋₊ ≤ N n := by
        simpa using Nat.floor_mono (mul_le_mul_of_nonneg_left ha₁.le (Nat.cast_nonneg (N n)))
      dsimp only [Function.comp_apply, ρ, jointBridgePrefixDensity]
      rw [hn.1, hn.2]
      simp only [round_natCast, Nat.cast_nonneg, Int.ofNat_le, Int.toNat_natCast, true_and,
        hmn, twoCoordinateNormalizer_eq_mul, NNReal.coe_mul, (hw n).1, (hw n).2]
  · intro ε η hε hη
    exact combine_terminal_windows (fun n => (B n).map pairFst) (fun n => (B n).map pairSnd)
      (hHterminal hε hη) (hRterminal hε hη)
  · intro ε η hε hη
    obtain ⟨δ, hδ, hb⟩ := exists_bridge_terminalWindow hε hη
    have hf : Measurable (pairFst (T := 1)) := D.measurable_postcomp _
    have hs : Measurable (pairSnd (T := 1)) := D.measurable_postcomp _
    have hfst : pairFst ∘ pair = (Prod.fst : D 1 ℝ × D 1 ℝ → D 1 ℝ) := rfl
    have hsnd : pairSnd ∘ pair = (Prod.snd : D 1 ℝ × D 1 ℝ → D 1 ℝ) := rfl
    exact ⟨δ, hδ, by simpa [L, Measure.map_map hf (hm _), hfst] using hb,
      by simpa [L, Measure.map_map hs (hm _), hsnd] using hb⟩

/-- Exact ordinary-residual recombination with coefficient `N * Dbullet / (A * Dcirc)`. -/
theorem residualPath_eq_add_hiddenPath (N A : ℕ) (Dbullet Dcirc : ℝ)
    (x : ℕ → ℕ × ℕ) (t : Set.Icc (0 : ℝ) 1) :
    ordinaryResidualPath N Dcirc x t = residualCenteredPath N A Dbullet Dcirc x t +
      ((N : ℝ) * Dbullet / ((A : ℝ) * Dcirc)) * hiddenCenteredPath N A Dbullet x t := by
  dsimp [residualCenteredPath]
  by_cases hA : (A : ℝ) = 0
  · simp [hA]
  by_cases hDc : Dcirc = 0
  · simp [hDc]
  field_simp
  ring
/-- Exact clock recombination for `A = K+1`, `K > 0` and `Dbullet ≠ 0`, including the
finite-`K` term `u/K`. At zero hidden scale the hidden path is identically zero. -/
theorem clockPath_eq_hidden_add (N K : ℕ) (hK : 0 < K) (Dbullet : ℝ) (hDb : Dbullet ≠ 0)
    (x : ℕ → ℕ × ℕ) (t : Set.Icc (0 : ℝ) 1) :
    clockPath N K x t = (Dbullet / (K : ℝ)) *
      hiddenCenteredPath N (K + 1) Dbullet x t + (t : ℝ) / (K : ℝ) := by
  have hKn : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp only [clockPath, hiddenCenteredPath, movingWalkPath, driftPath, linearPath,
    realStepPath_apply, ofContinuous, coe_mk, ContinuousMap.coe_mk, one_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- Map the pair `(Wbr, Xbr)` to its second component plus `α` times its first,
so the path is `Xbr + α Wbr`. -/
noncomputable def bridgeAddPath (α : ℝ) (p : D 1 ℝ × D 1 ℝ) : D 1 ℝ :=
  D.postcomp ⟨fun q : ℝ × ℝ => q.2 + α * q.1, by fun_prop⟩ (pairedPath p.1 p.2)

/-- The bridge linear-combination map is Borel measurable. -/
theorem measurable_bridgeAddPath (α : ℝ) : Measurable (bridgeAddPath α) := by
  exact (D.measurable_postcomp _).comp measurable_pairedPath

/-- For independent standard Brownian bridges in order `(Wbr, Xbr)`, Gaussian covariance
identifies the law of `Xbr + α Wbr` as the standard bridge scaled by `sqrt (1 + α²)`. -/
theorem independentBridge_add_law (α : ℝ) :
    ((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath α) =
      bridgeD ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _⟩ := by
  exact gaussian_bridge_add α (bridgeAddPath α) (measurable_bridgeAddPath α)
    (fun _ _ => rfl)

/-- Corollary 4.14 [FerayKortchemski2018Corrigendum], residual clause:
the ordinary residual converges to
`Xbr + α Wbr`, where `α` is the limit of `N * Dbullet / (A * Dcirc)`. -/
theorem ordinaryResidualLaw_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    Tendsto (fun n => ordinaryResidualLaw w N A Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath α))) := by
  let β (n : ℕ) : ℝ := (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n)
  let P := fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)
  let Q := ((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2)
  let F : D 1 (ℝ × ℝ) × ℝ → D 1 ℝ := fun p => (recombineClock (p.1, (p.2, 0, 0))).1
  have hF : Continuous F := continuous_fst.comp (continuous_recombineClock.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have hMb (b : ℝ) : Measurable (fun q => F (q, b)) := by
    exact (hF.comp (continuous_id.prodMk continuous_const)).measurable
  have hrow (n : ℕ) :
      (P n).map (fun q => F (q, β n)) = ordinaryResidualLaw w N A Dcirc n (hN n) (hpos n) := by
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun q => F (q, β n))
      (Measure.map _ (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) (hpos n)).toMeasure) = _
    rw [Measure.map_map (hMb (β n)) (by exact Measurable.of_discrete),
      ordinaryResidualLaw_eq_map]
    congr 1
    funext p
    apply Skorokhod.ext
    intro t
    change F (jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n)
        (extendTwoCoordinateIncrements p), β n) t =
      ordinaryResidualPath (N n) (Dcirc n) (extendTwoCoordinateIncrements p) t
    simpa [F, recombineClock_fst, β, jointCenteredPath] using
      (residualPath_eq_add_hiddenPath (N n) (A n) (Dbullet n) (Dcirc n)
        (extendTwoCoordinateIncrements p) t).symm
  have hlim : Q.map (fun q => F (q, α)) =
      ((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath α) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hMb α) measurable_pairedPath]
    congr 1
    funext p
    apply Skorokhod.ext
    intro t
    simp [F, recombineClock_fst, bridgeAddPath]
  have h := tendsto_map_with_parameter (P := P) (Q := Q) (c := β) hbridge hα hF
  simpa only [hrow, hlim] using h

/-- Corollary 4.14 [FerayKortchemski2018Corrigendum], normalized form.
Divide the ordinary residual path by the fixed factor `sqrt (1 + α²)` to obtain a
standard Brownian bridge in the limit. Here `hα` gives the coefficient limit `α`,
and the corresponding spatial factor for the signed sums is `sqrt (1 + α²) * Dcirc`. -/
theorem ordinaryResidualLaw_normalized_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    Tendsto (fun n => (ordinaryResidualLaw w N A Dcirc n (hN n) (hpos n)).map
      (mulPath ((Real.sqrt (1 + α ^ 2))⁻¹))) atTop
      (𝓝 (bridgeD 1)) := by
  let c := Real.sqrt (1 + α ^ 2)
  have hc : c ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hmul : Continuous (mulPath (T := 1) c⁻¹) :=
    D.continuous_postcomp ⟨fun x => c⁻¹ * x, continuous_const.mul continuous_id⟩
  have hscaled :
      (bridgeD ⟨c, Real.sqrt_nonneg _⟩).map (mulPath c⁻¹) = bridgeD 1 := by
    apply ProbabilityMeasure.toMeasure_injective
    have hm : Measurable (fun g : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) (c • g)) :=
      Skorokhod.measurable_ofContinuous.comp (by fun_prop)
    rw [ProbabilityMeasure.toMeasure_map, coe_bridgeD (1 : ℝ≥0),
      coe_bridgeD (⟨c, Real.sqrt_nonneg _⟩ : ℝ≥0)]
    change Measure.map (mulPath c⁻¹)
        (Measure.map (fun g : C(unitInterval, ℝ) => ofContinuous (T := 1) (c • g))
          (BGW.ContinuumTrees.BrownianBridge.law : Measure C(unitInterval, ℝ))) = _
    rw [Measure.map_map hmul.measurable hm]
    congr 1
    funext g
    apply Skorokhod.ext
    intro t
    change c⁻¹ * (c * g t) = 1 * g t
    rw [← mul_assoc, inv_mul_cancel₀ hc]
  have h := ordinaryResidualLaw_tendsto w N A Dbullet Dcirc α hN hpos hbridge hα
  rw [independentBridge_add_law] at h
  rw [← hscaled]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hmul

/-- Corollary 4.14 [FerayKortchemski2018Corrigendum], joint residual/clock clause.
The residual limit retains
`α Wbr`; the clock error tends jointly to zero under `Dbullet/K → 0` and `K → ∞`. -/
theorem ordinaryJointClock_tendsto (w : ℕ → VertexType → ℕ → ℝ≥0)
    (N A K : ℕ → ℕ) (Dbullet Dcirc : ℕ → ℝ) (α : ℝ)
    (hN : ∀ n, 0 < N n)
    (hpos : ∀ n, 0 < twoCoordinateNormalizer (w n) (N n) (A n) (N n - 1))
    (hA : ∀ᶠ n in atTop, A n = K n + 1) (hK : Tendsto K atTop atTop)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n)
    (hDbK : Tendsto (fun n => Dbullet n / (K n : ℝ)) atTop (𝓝 0))
    (hbridge : Tendsto (fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)) atTop
      (𝓝 (((bridgeD 1).prod (bridgeD 1)).map (fun p => pairedPath p.1 p.2))))
    (hα : Tendsto (fun n => (N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n))
      atTop (𝓝 α)) :
    Tendsto (fun n => ordinaryResidualClockLaw w N A K Dcirc n (hN n) (hpos n)) atTop
      (𝓝 ((((bridgeD 1).prod (bridgeD 1)).map (bridgeAddPath α)).prod
        (⟨Measure.dirac 0, inferInstance⟩ : ProbabilityMeasure ℝ))) := by
  let P := fun n => jointBridgeLaw w N A Dbullet Dcirc n (hN n) (hpos n)
  let W := (bridgeD 1).prod (bridgeD 1)
  let Q := W.map (fun p => pairedPath p.1 p.2)
  let β (n : ℕ) : ℝ × ℝ × ℝ :=
    ((N n : ℝ) * Dbullet n / ((A n : ℝ) * Dcirc n), Dbullet n / (K n : ℝ), (K n : ℝ)⁻¹)
  have hK' : Tendsto (fun n => (K n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hβ : Tendsto β atTop (𝓝 (α, 0, 0)) := hα.prodMk_nhds (hDbK.prodMk_nhds hK')
  have h := tendsto_map_with_parameter hbridge hβ continuous_recombineClock
  have hrow : ∀ᶠ n in atTop, (P n).map (fun x => recombineClock (x, β n)) =
      ordinaryResidualClockLaw w N A K Dcirc n (hN n) (hpos n) := by
    filter_upwards [hA, hK.eventually_ge_atTop 1, hDb] with n ha hk hdb
    let _ : MeasurableSpace (TwoCoordinateBridge (N n) (A n) (N n - 1)) := ⊤
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ordinaryResidualClockLaw_eq_map]
    let f : D 1 (ℝ × ℝ) → D 1 ℝ × ℝ := fun x => recombineClock (x, β n)
    let g : TwoCoordinateBridge (N n) (A n) (N n - 1) → D 1 (ℝ × ℝ) := fun p =>
      jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) (extendTwoCoordinateIncrements p)
    change Measure.map f (Measure.map g
      (twoCoordinateLaw (w n) (N n) (A n) (N n - 1) (hpos n)).toMeasure) = _
    have hf : Measurable f :=
      (continuous_recombineClock.comp (continuous_id.prodMk continuous_const)).measurable
    rw [Measure.map_map hf Measurable.of_discrete]
    congr 1
    funext p
    let x := extendTwoCoordinateIncrements p
    change recombineClock (jointCenteredPath (N n) (A n) (Dbullet n) (Dcirc n) x, β n) =
      (ordinaryResidualPath (N n) (Dcirc n) x, clockError (N n) (K n) x)
    apply Prod.ext
    · apply Skorokhod.ext
      intro t
      rw [recombineClock_fst]
      exact (residualPath_eq_add_hiddenPath _ _ _ _ x t).symm
    · rw [recombineClock_snd, clockError]
      congr 1
      funext t
      congr 1
      simpa only [β, jointCenteredPath, pairedPath_apply, ha, div_eq_inv_mul, mul_comm] using
        (clockPath_eq_hidden_add (N n) (K n) hk (Dbullet n) hdb.ne' x t).symm
  have hlim : Q.map (fun x => recombineClock (x, (α, 0, 0))) =
      (W.map (bridgeAddPath α)).prod (diracProba (0 : ℝ)) := by
    let f : D 1 (ℝ × ℝ) → D 1 ℝ × ℝ := fun x => recombineClock (x, (α, 0, 0))
    have hf : Measurable f :=
      (continuous_recombineClock.comp (continuous_id.prodMk continuous_const)).measurable
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q.map f : ProbabilityMeasure _) : Measure (D 1 ℝ × ℝ)) = _
    simp only [Q, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
      Measure.map_map hf measurable_pairedPath]
    change Measure.map (f ∘ fun p : D 1 ℝ × D 1 ℝ => pairedPath p.1 p.2)
        (W : Measure (D 1 ℝ × D 1 ℝ)) =
      (Measure.map (bridgeAddPath α) (W : Measure (D 1 ℝ × D 1 ℝ))).prod (Measure.dirac 0)
    have hz : Measurable (fun x : D 1 ℝ => (x, (0 : ℝ))) :=
      measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac, Measure.map_map hz (measurable_bridgeAddPath α)]
    congr 1
    funext p
    apply Prod.ext
    · apply Skorokhod.ext
      intro t
      change (recombineClock (pairedPath p.1 p.2, (α, 0, 0))).1 t = bridgeAddPath α p t
      rw [recombineClock_fst]
      rfl
    · change (recombineClock (pairedPath p.1 p.2, (α, 0, 0))).2 = 0
      simp [recombineClock_snd]
  change Tendsto _ atTop (𝓝 ((W.map (bridgeAddPath α)).prod (diracProba (0 : ℝ))))
  rw [← hlim]
  exact h.congr' hrow
end BGW.Multitype.TwoType
