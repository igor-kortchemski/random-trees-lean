/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxWalk
import all BGW.ContinuumTrees.BridgeConvergence.CriticalDriftAuxDensity
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxTerminal

/-!
# Private terminal windows for critically drifting bridges

The zero-tilt form of the generic reversal estimate is fed by stable small-block maxima and the
stable strict-prefix density bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RandomWalk BGW.Probability.RealWalk
open BGW.StableTrees.Attraction

private def initialExceedStable {T : ℝ} (c r : ℝ) : Set (D T ℝ) :=
  {x | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ c ∧ r < |x t|}

private theorem measurableSet_initialExceedStable {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (initialExceedStable (T := T) c r) := by
  let J : Set (Set.Icc (0 : ℝ) T) := Iic ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Iic
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : initialExceedStable (T := T) c r = ⋃ q : KT, {x | r < |x q.val.val|} := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      have htJ : t ∈ J := ht
      obtain ⟨q, hq, hxq⟩ := hK ℝ x {z | r < |z|}
        (isOpen_lt continuous_const continuous_abs) ⟨t, htJ⟩ hx
      exact mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩
    · intro hx
      obtain ⟨q, hq⟩ := mem_iUnion.mp hx
      exact ⟨q.val.val, q.val.property, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q => measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (measurable_eval (E := ℝ) q.val.val))

private theorem measurable_movingWalkPath_stable (m : ℕ) (B : ℝ) (n : ℕ) :
    Measurable (movingWalkPath m B n) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (movingWalkPath m B n)
    (inferInstance : MeasurableSpace (D 1 ℝ)) ≤ _
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
    dense_univ zero_le_one (Set.mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  have heval : Measurable (fun ω : ℕ → ℕ => movingWalkPath m B n ω t) := by
    change Measurable (fun ω : ℕ → ℕ =>
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (ω i : ℝ)) / B -
        (m / B) * (t : ℝ))
    fun_prop
  exact heval.comap_le

private theorem movingWalkLaw_initial_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      (movingWalkLaw (fun _ => ν) m r n : Measure (D 1 ℝ))
        (initialExceedStable c ε) ≤ ENNReal.ofReal η := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  let hreal := isRealStableAttracted_centered hatt
  obtain ⟨δ, hδ, N, hN⟩ := hreal.small_block_max (ε / 2) (half_pos hε) η hη
  have hdrift := movingDrift_uniform_attracted hatt hend (ε / 4) (by positivity)
  set κ := |lam|
  set c := min (min δ (ε / (4 * (κ + 1)))) (1 / 2)
  have hc : 0 < c := lt_min (lt_min hδ (by positivity)) (by norm_num)
  have hcδ : c ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hcκ : c ≤ ε / (4 * (κ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hdrift, eventually_pos_attracted hatt, eventually_ge_atTop N] with n hdn hrn hnN
  have hκ : 0 ≤ κ := abs_nonneg _
  have hκc : κ * c ≤ ε / 4 := by
    calc
      κ * c ≤ κ * (ε / (4 * (κ + 1))) := mul_le_mul_of_nonneg_left hcκ hκ
      _ = ε / 4 * (κ / (κ + 1)) := by field_simp
      _ ≤ ε / 4 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i => (ω i : ℝ) - stepMean ν
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean ν)).comp
      (measurable_pi_apply i)
  let M := maxExceed ⌊c * n⌋₊ (ε / 2 * r n)
  have hsub : movingWalkPath (m n) (r n) n ⁻¹' initialExceedStable c ε ⊆ ctr ⁻¹' M := by
    rintro ω ⟨t, htc, hxt⟩
    set K := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hK
    refine ⟨K, ?_, ?_⟩
    · apply Nat.floor_mono
      nlinarith [t.2.1]
    · have hdt := hdn t
      have hdrift_eq : movingDrift (m n) (r n) n (stepMean ν) t =
          (K : ℝ) * stepMean ν / r n - (m n : ℝ) / r n * t := by
        change partialSum (fun _ => stepMean ν) K / r n - (m n : ℝ) / r n * t = _
        simp [partialSum]
      have hlinpath : linearPath (-lam) t = -lam * t := rfl
      rw [hdrift_eq, hlinpath] at hdt
      set Dn := (K : ℝ) * stepMean ν / r n - (m n : ℝ) / r n * t with hDn
      have hpath : movingWalkPath (m n) (r n) n ω t =
          partialSum (ctr ω) K / r n + Dn := by
        simp only [movingWalkPath, driftPath_apply, realStepPath_apply]
        rw [← hK, hDn]
        simp only [ctr, partialSum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      have hlin : |(-lam) * (t : ℝ)| ≤ ε / 4 := by
        rw [abs_mul, abs_neg, abs_of_nonneg t.2.1]
        exact (mul_le_mul_of_nonneg_left htc hκ).trans hκc
      have hD : |Dn| ≤ ε / 2 := by
        calc
          |Dn| = |(Dn - -lam * t) + -lam * t| := by congr 1; ring
          _ ≤ |Dn - -lam * t| + |-lam * t| := abs_add_le _ _
          _ ≤ ε / 4 + ε / 4 := add_le_add hdt hlin
          _ = ε / 2 := by ring
      rw [hpath] at hxt
      have hs : ε / 2 < |partialSum (ctr ω) K| / r n := by
        have habs := abs_add_le (partialSum (ctr ω) K / r n) Dn
        rw [abs_div, abs_of_pos hrn] at habs
        linarith
      rw [lt_div_iff₀ hrn] at hs
      exact hs
  have hE := measurableSet_initialExceedStable (T := 1) (r := ε) hc.le (by linarith)
  have htail : maxTail (centeredAttractedRealLaw ν (stepMean ν)) ⌊c * n⌋₊
      (ε / 2 * r n) ≤ η := by
    apply hN n hnN
    have hf := Nat.floor_le (mul_nonneg hc.le (Nat.cast_nonneg n))
    nlinarith
  calc
    (movingWalkLaw (fun _ => ν) m r n : Measure (D 1 ℝ)) (initialExceedStable c ε) =
        (natIidLaw ν : Measure (ℕ → ℕ))
          (movingWalkPath (m n) (r n) n ⁻¹' initialExceedStable c ε) :=
      Measure.map_apply (measurable_movingWalkPath_stable _ _ _) hE
    _ ≤ (natIidLaw ν : Measure (ℕ → ℕ)) (ctr ⁻¹' M) := measure_mono hsub
    _ = Measure.map ctr (natIidLaw ν : Measure (ℕ → ℕ)) M :=
      (Measure.map_apply hctr (measurableSet_maxExceed _ _)).symm
    _ = (iidLaw (centeredAttractedRealLaw ν (stepMean ν)) : Measure (ℕ → ℝ)) M := by
      rw [map_natIidLaw_center_constant]
    _ = ENNReal.ofReal (maxTail (centeredAttractedRealLaw ν (stepMean ν)) ⌊c * n⌋₊
          (ε / 2 * r n)) := (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal htail

private theorem terminalDrift_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ => (m n : ℝ) / (n * r n)) atTop (𝓝 0) := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  have htop : Tendsto r atTop atTop := TransformConvergence.tendsto_atTop _ hatt
  have hm : Tendsto (fun n => stepMean ν / r n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop htop
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := (hend.mul hinv).add hm
  rw [mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  field_simp
  ring

private theorem zeroTiltSummable (ν : PMF ℕ) :
    Summable (fun k : ℕ => Real.exp ((0 : ℝ) * (k : ℝ)) * (ν k).toReal) := by
  have h := ENNReal.summable_toReal (f := fun k => ν k) (by simp)
  apply h.congr
  intro k
  simp only [zero_mul, Real.exp_zero, one_mul]

private theorem terminalWindow_stable {ν : PMF ℕ} {α lam : ℝ} {r : ℕ → ℝ}
    (hint : Integrable (fun z : ℤ => (z : ℝ)) (stepIntegerMeasure ν))
    (hspan : HasSpan (stepIntegerMeasure ν) 1) (hmono : Monotone r)
    (hatt : IsStableAttracted (stepIntegerMeasure ν) α (stepMean ν) r)
    {m : ℕ → ℕ}
    (hend : Tendsto (fun n => ((m n : ℝ) - n * stepMean ν) / r n) atTop (𝓝 lam))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights ν) n (m n))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw ν m r n (hpos n) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  let _ : IsProbabilityMeasure (stepIntegerMeasure ν) := by
    unfold stepIntegerMeasure
    infer_instance
  let θ : ℕ → ℝ := fun _ => 0
  let hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (ν k).toReal) :=
    fun _ => zeroTiltSummable ν
  have hzero : movingStepLaw ν θ hθsum = fun _ => ν := by
    funext n
    exact tiltedStepLaw_zero ν (hθsum n)
  have ha : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨C, hC⟩ := movingPrefixDensity_bounded_stable hint hspan hmono hatt hend ha
  have hb : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D ((1 / 2 : ℝ≥0) : ℝ) ℝ,
      movingPrefixDensity (movingStepLaw ν θ hθsum) m r n (1 / 2 : ℝ≥0) x ≤ C := by
    refine ⟨C, ?_⟩
    filter_upwards [hC] with n hn x
    simpa only [hzero] using (hn x).2
  apply movingBridge_terminalWindow_of_initial_bound ν θ m hθsum r
    (eventually_pos_attracted hatt) (terminalDrift_stable hatt hend) _ hpos ha hb hε hη
  intro r q hr hq
  simpa only [initialExceedStable, hzero] using movingWalkLaw_initial_stable hatt hend hr hq

end BGW.Probability.BridgeConvergence
