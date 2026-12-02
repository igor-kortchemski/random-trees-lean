/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Multitype.TwoType.JointBridgeLimitAux
import BGW.StableTrees.WalkPathTightness
import BGW.Probability.SkorokhodLift
import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity
import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
/-! # Path resampling and prefix convergence for two-coordinate rows -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators
open BGW.Skorokhod BGW.Probability.BridgeConvergence BGW.ContinuumTrees.BrownianD

namespace BGW.Multitype.TwoType

open BGW.Probability.WeightedBridge (normalizer)

/-- A scalar normalizer LLT centered at `k * m n`, with variance parameter `k / L n`
in units of the spatial scale `Dscale n`. The estimate is uniform in integer sites and
in lengths between `δ * L n` and `2 * L n` for each fixed `δ > 0`. Negative sites have
mass zero. The positive reference lengths and scales are supplied by the applications. -/
def UniformRowNormalizerGaussianLLT (ν : ℕ → PMF ℕ) (L : ℕ → ℕ)
    (m Dscale : ℕ → ℝ) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ n in atTop, ∀ k : ℕ,
    δ * (L n : ℝ) ≤ (k : ℝ) → (k : ℝ) ≤ 2 * (L n : ℝ) → ∀ z : ℤ,
      |Dscale n * (if z < 0 then 0 else
          (normalizer (stepWeights (ν n)) k z.toNat : ℝ)) -
        normalDensity ((k : ℝ) / (L n : ℝ)) (((z : ℝ) - k * m n) / Dscale n)| < ε

end BGW.Multitype.TwoType

namespace BGW.Multitype.TwoType.JointBridgeLimitPrefixAux

open JointBridgeLimitAux

/-- Measurability of an observation into Skorokhod space follows from its evaluations. -/
theorem measurable_D_of_eval {α E : Type*} [MeasurableSpace α] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    {T : ℝ} {F : α → D T E} (hT : 0 ≤ T)
    (hF : ∀ t, Measurable (fun x => F x t)) : Measurable F := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap F (inferInstance : MeasurableSpace (D T E)) ≤
    (inferInstance : MeasurableSpace α)
  conv_lhs =>
    rw [measurableSpace_eq_iSup_comap_eval (T := T) (E := E) (S := Set.univ)
      dense_univ hT (by simp)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def]
  intro t _
  exact (hF t).comap_le

/-- A countable row can be resampled together with its convergent observations. -/
theorem tendsto_from_countable_observations
    {C X Y : Type*} [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure C) {Q : ProbabilityMeasure X}
    {U : ℕ → C → X} {V : ℕ → C → Y} {F : X → Y}
    (hF : Measurable F) (hU : Tendsto (fun n => (P n).map (U n)) atTop (𝓝 Q))
    {good : X → Prop} (hgood : ∀ᵐ x ∂(Q : Measure X), good x)
    (h : ∀ (c : ℕ → C) x, good x → Tendsto (fun n => U n (c n)) atTop (𝓝 x) →
      Tendsto (fun n => V n (c n)) atTop (𝓝 (F x))) :
    Tendsto (fun n => (P n).map (V n)) atTop (𝓝 (Q.map F)) := by
  obtain ⟨K, A, B, hK, hA, hB, hAB, hBlaw, hlim⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P U (fun _ => measurable_of_countable _) Q hU
  have hKlaw (n : ℕ) : Measure.map (K n) (volume : Measure unitInterval) = (P n : Measure C) := by
    have e := congrArg (Measure.map (Prod.fst : C × X → C)) (hAB n)
    have hgraph : Measurable (fun c => (c, U n c)) := measurable_of_countable _
    rw [Measure.map_map measurable_fst ((hK n).prodMk (hA n)),
      Measure.map_map measurable_fst hgraph] at e
    exact e.trans Measure.map_id
  have hBg : ∀ᵐ ω ∂(volume : Measure unitInterval), good (B ω) := by
    apply ae_of_ae_map hB.aemeasurable
    rwa [hBlaw]
  have hV (n : ℕ) : Measurable (V n) := measurable_of_countable _
  have hconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun n => V n (K n ω)) atTop (𝓝 (F (B ω))) := by
    filter_upwards [hlim, hBg] with ω hω hg
    exact h (fun n => K n ω) (B ω) hg (hω.2.congr fun n => hω.1 n)
  have hdist := tendstoInDistribution_of_ae_tendsto
    (fun n => ((hV n).comp (hK n)).aemeasurable) (hF.comp hB).aemeasurable hconv
  refine (hdist.tendsto.congr' (Eventually.of_forall fun n => ?_)).trans_eq ?_
  · apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (V n ∘ K n) (volume : Measure unitInterval) = _
    rw [← Measure.map_map (hV n) (hK n), hKlaw]
    rfl
  · congr 1
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (F ∘ B) (volume : Measure unitInterval) = _
    rw [← Measure.map_map hF hB, hBlaw]
    rfl

/-- The law of a Wiener prefix is Wiener law on the shorter interval. -/
theorem map_wiener_restrict {T a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) :
    (wienerD 1 T).map (BGW.Skorokhod.restrict haT) = wienerD 1 a := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, coe_wienerD, coe_wienerD]
  change Measure.map (BGW.Skorokhod.restrict haT) (Measure.map ofContinuous
    (Measure.map (fun ω => (1 : ℝ) • brownianPath T ω) gaussianLimit)) =
    Measure.map ofContinuous (Measure.map (fun ω => (1 : ℝ) • brownianPath a ω) gaussianLimit)
  have h₁ := BGW.Skorokhod.measurable_ofContinuous (T := T)
  have h₂ := BGW.Skorokhod.measurable_ofContinuous (T := a)
  have hb (s : ℝ) : Measurable (fun ω => (1 : ℝ) • brownianPath s ω) := by fun_prop
  rw [Measure.map_map (measurable_restrict_of_nonneg ha haT) h₁,
    Measure.map_map ((measurable_restrict_of_nonneg ha haT).comp h₁) (hb T),
    Measure.map_map h₂ (hb a)]
  rfl

/-- Truncate a row with a measurable length that may depend on the other row. -/
private def takeRow (k : ℕ) (x : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin k => x i)

/-- Evaluating a retained coordinate of a truncated row recovers the original step. -/
private theorem takeRow_get (k : ℕ) (x : ℕ → ℕ) {i : ℕ} (hi : i < k) :
    ((takeRow k x)[i]?).getD 0 = x i := by
  simp [takeRow, hi]

/-- Truncation is measurable jointly in the retained length and the original row. -/
private theorem measurable_takeRow [MeasurableSpace (List ℕ)] :
    Measurable (fun p : ℕ × (ℕ → ℕ) => takeRow p.1 p.2) :=
  measurable_from_prod_countable_right fun k =>
    (measurable_of_countable (fun p : Fin k → ℕ => List.ofFn p)).comp (measurable_prefix k)

/-- The joint walk converges by lifting the two scalar walks to a common coupling. -/
theorem tendsto_grouped_rows (μ ν : ℕ → PMF ℕ) (N A : ℕ → ℕ)
    (Dbullet Dcirc : ℕ → ℝ)
    (grouped : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ × ℕ)
    (hgrouped : ∀ ω i, grouped ω i = (ω.1 i, ∑ j ∈ Finset.range (ω.1 i),
      ω.2 ((∑ k ∈ Finset.range i, ω.1 k) + j)))
    (J : ℕ → ((ℕ → ℕ) × (ℕ → ℕ)) → D 1 (ℝ × ℝ))
    (hJ : ∀ n ω (t : Set.Icc (0 : ℝ) 1),
      let f := movingWalkPath (A n) (Dbullet n) (N n) ω.1 t
      J n ω t = (f, realStepPath 1 (N n) (Dcirc n)
        (fun i => ((((grouped ω i).2 : ℤ) - 1 : ℤ) : ℝ)) t -
          ((N n : ℝ) / A n * Dbullet n * f) / Dcirc n))
    (pair : D 1 ℝ × D 1 ℝ → D 1 (ℝ × ℝ)) (hpair : Measurable pair)
    (hpairEval : ∀ (f g : D 1 ℝ) (t : Set.Icc (0 : ℝ) 1), pair (f, g) t = (f t, g t))
    (hA : ∀ᶠ n in atTop, 0 < A n)
    (hDb : ∀ᶠ n in atTop, 0 < Dbullet n) (hDc : Tendsto Dcirc atTop atTop)
    (hDbA : Tendsto (fun n => Dbullet n / (A n : ℝ)) atTop (𝓝 0))
    (hmeanν : ∀ᶠ n in atTop, stepMean (ν n) = (N n : ℝ) / (A n : ℝ))
    (hH : Tendsto (fun n => (natIidLaw (μ n)).map
      (movingWalkPath (A n) (Dbullet n) (N n))) atTop (𝓝 (wienerD 1 1)))
    (hW : Tendsto (fun n => (natIidLaw (ν n)).map
      (fun ω => realStepPath 2 (A n) (Dcirc n) (fun i => (ω i : ℝ) - stepMean (ν n))))
        atTop (𝓝 (wienerD 1 2))) :
    Tendsto (fun n => ((natIidLaw (μ n)).prod (natIidLaw (ν n))).map (J n)) atTop
      (𝓝 (((wienerD 1 1).prod (wienerD 1 1)).map pair)) := by
  let _ : MeasurableSpace (List ℕ) := ⊤
  let Rows := (ℕ → ℕ) × (ℕ → ℕ)
  let C := List ℕ × List ℕ
  let P (n : ℕ) := (natIidLaw (μ n)).prod (natIidLaw (ν n))
  let H (n : ℕ) := movingWalkPath (A n) (Dbullet n) (N n)
  let V (n : ℕ) (ω : ℕ → ℕ) := realStepPath 2 (A n) (Dcirc n)
    (fun i => (ω i : ℝ) - stepMean (ν n))
  let encode (n : ℕ) (ω : Rows) : C :=
    (takeRow (N n) ω.1,
      takeRow ((∑ i ∈ Finset.range (N n), ω.1 i) + 2 * A n) ω.2)
  let decode (p : C) : Rows := (fun i => (p.1[i]?).getD 0, fun i => (p.2[i]?).getD 0)
  have he (n : ℕ) : Measurable (encode n) := by
    have hm : Measurable (fun ω : Rows => (∑ i ∈ Finset.range (N n), ω.1 i) + 2 * A n) :=
      (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst).add_const _
    exact (measurable_takeRow.comp (measurable_const.prodMk measurable_fst)).prodMk
      (measurable_takeRow.comp (hm.prodMk measurable_snd))
  have hHmeas (n : ℕ) : Measurable (H n) := by
    apply measurable_D_of_eval zero_le_one
    intro t
    change Measurable (fun x : ℕ → ℕ =>
      (∑ i ∈ Finset.range ⌊(N n : ℝ) * (t : ℝ)⌋₊, (x i : ℝ)) / Dbullet n -
        (A n / Dbullet n) * (t : ℝ))
    fun_prop
  have hVmeas (n : ℕ) : Measurable (V n) :=
    (measurable_realStepPath _ _ _).comp
      (Measurable.of_eval fun i =>
        (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (ν n))).comp
          (measurable_pi_apply i))
  have hJobs (n : ℕ) (ω : Rows) :
      J n (decode (encode n ω)) = J n ω ∧
      (H n (decode (encode n ω)).1, V n (decode (encode n ω)).2) = (H n ω.1, V n ω.2) := by
    let x := decode (encode n ω)
    have hb (i : ℕ) (hi : i < N n) : x.1 i = ω.1 i := takeRow_get _ _ hi
    have hg (i : ℕ) (hi : i < N n) :
        grouped x i = grouped ω i := by
      have hstart : (∑ k ∈ Finset.range i, x.1 k) = ∑ k ∈ Finset.range i, ω.1 k :=
        Finset.sum_congr rfl fun k hk => hb k ((Finset.mem_range.mp hk).trans hi)
      simp only [hgrouped, hb i hi, hstart, Prod.mk.injEq, true_and]
      apply Finset.sum_congr rfl
      intro k hk
      apply takeRow_get
      have hs : (∑ j ∈ Finset.range (i + 1), ω.1 j) ≤ ∑ j ∈ Finset.range (N n), ω.1 j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hi)
      rw [Finset.sum_range_succ] at hs
      have hkk := Finset.mem_range.mp hk
      omega
    have hgrid {L : ℕ} {T : ℝ} (t : Set.Icc (0 : ℝ) T) :
        ⌊(L : ℝ) * (t : ℝ)⌋₊ ≤ ⌊(L : ℝ) * T⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg L))
    have h₁ : H n x.1 = H n ω.1 := by
      apply Skorokhod.ext
      intro t
      have ht : ⌊(N n : ℝ) * (t : ℝ)⌋₊ ≤ N n := by simpa using hgrid t
      simp only [H, movingWalkPath, driftPath, realStepPath_apply, coe_mk]
      congr 2
      exact Finset.sum_congr rfl fun i hi => congrArg (fun x : ℕ => (x : ℝ))
        (hb i ((Finset.mem_range.mp hi).trans_le ht))
    have h₂ : V n x.2 = V n ω.2 := by
      apply Skorokhod.ext
      intro t
      have ht : ⌊(A n : ℝ) * (t : ℝ)⌋₊ ≤ 2 * A n := by
        have hm : (A n : ℝ) * (2 : ℝ) = ((2 * A n : ℕ) : ℝ) := by push_cast; ring
        simpa only [hm, Nat.floor_natCast] using hgrid (L := A n) t
      simp only [V, realStepPath_apply]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        dsimp only
        rw [show x.2 i = ω.2 i from takeRow_get _ _
          (((Finset.mem_range.mp hi).trans_le ht).trans_le (Nat.le_add_left _ _))]
    refine ⟨?_, Prod.ext h₁ h₂⟩
    apply Skorokhod.ext
    intro t
    have ht : ⌊(N n : ℝ) * (t : ℝ)⌋₊ ≤ N n := by simpa using hgrid t
    have hg' (i : ℕ) (hi : i ∈ Finset.range ⌊(N n : ℝ) * (t : ℝ)⌋₊) :
        grouped x i = grouped ω i :=
      hg i ((Finset.mem_range.mp hi).trans_le ht)
    rw [hJ, hJ]
    apply Prod.ext
    · exact congrArg (fun f : D 1 ℝ => f t) h₁
    · have ho : realStepPath 1 (N n) (Dcirc n)
          (fun i => ((((grouped x i).2 : ℤ) - 1 : ℤ) : ℝ)) t =
        realStepPath 1 (N n) (Dcirc n)
          (fun i => ((((grouped ω i).2 : ℤ) - 1 : ℤ) : ℝ)) t := by
        simp only [realStepPath_apply]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by dsimp only; rw [hg' i hi]
      change _ - (↑(N n) / ↑(A n) * Dbullet n * H n x.1 t) / Dcirc n =
        _ - (↑(N n) / ↑(A n) * Dbullet n * H n ω.1 t) / Dcirc n
      rw [ho, h₁]
  let U (n : ℕ) (p : C) := (H n (decode p).1, V n (decode p).2)
  let O (n : ℕ) := (P n).map (encode n)
  let Q := (wienerD 1 1).prod (wienerD 1 2)
  let cut := BGW.Skorokhod.restrict (E := ℝ) (show (1 : ℝ) ≤ 2 by norm_num)
  let F (p : D 1 ℝ × D 2 ℝ) := pair (p.1, cut p.2)
  have hcut : Measurable cut := measurable_restrict_of_nonneg zero_le_one (by norm_num)
  have hF := hpair.comp (measurable_fst.prodMk (hcut.comp measurable_snd))
  have hU : Tendsto (fun n => (O n).map (U n)) atTop (𝓝 Q) := by
    have law (n : ℕ) : (O n).map (U n) =
        ((natIidLaw (μ n)).map (H n)).prod ((natIidLaw (ν n)).map (V n)) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [O, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
        Measure.map_map (measurable_of_countable (U n)) (he n)]
      rw [Measure.map_prod_map _ _ (hHmeas n) (hVmeas n)]
      congr 1
      exact funext fun ω => (hJobs n ω).2
    simp_rw [law]
    exact ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hH.prodMk_nhds hW)
  have hrow (n : ℕ) : (O n).map (J n ∘ decode) = (P n).map (J n) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [O, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_of_countable (J n ∘ decode)) (he n)]
    congr 1
    exact funext fun ω => (hJobs n ω).1
  have hlim : Q.map F = (((wienerD 1 1).prod (wienerD 1 1)).map pair) := by
    have hw : (wienerD 1 2).map cut = wienerD 1 1 :=
      map_wiener_restrict zero_le_one (by norm_num)
    rw [show (wienerD 1 1).prod (wienerD 1 1) =
      (wienerD 1 1).prod ((wienerD 1 2).map cut) by rw [hw]]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Q, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    have hm := Measure.map_prod_map (wienerD 1 1 : Measure (D 1 ℝ))
      (wienerD 1 2 : Measure (D 2 ℝ)) measurable_id hcut
    rw [Measure.map_id] at hm
    rw [hm]
    have hc : Measurable (Prod.map id cut : D 1 ℝ × D 2 ℝ → D 1 ℝ × D 1 ℝ) :=
      measurable_fst.prodMk (hcut.comp measurable_snd)
    rw [Measure.map_map hpair hc]
    rfl
  rw [← hlim]
  rw [show (fun n => (P n).map (J n)) =
    (fun n => (O n).map (J n ∘ decode)) from funext fun n => (hrow n).symm]
  apply tendsto_from_countable_observations O (show Measurable F from hF) hU
    (good := fun p => Continuous p.1 ∧ Continuous p.2)
  · have h₁ := (measurePreserving_fst (μ := (wienerD 1 1 : Measure (D 1 ℝ)))
        (ν := (wienerD 1 2 : Measure (D 2 ℝ)))).quasiMeasurePreserving.ae
      (ae_mem_range_ofContinuous_wienerD 1 1)
    have h₂ := (measurePreserving_snd (μ := (wienerD 1 1 : Measure (D 1 ℝ)))
        (ν := (wienerD 1 2 : Measure (D 2 ℝ)))).quasiMeasurePreserving.ae
      (ae_mem_range_ofContinuous_wienerD 1 2)
    filter_upwards [h₁, h₂] with p hp hq
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨hf ▸ f.continuous, hg ▸ g.continuous⟩
  · intro c p hp hconv
    let x (n : ℕ) := decode (c n)
    let f (n : ℕ) := H n (x n).1
    let g (n : ℕ) := V n (x n).2
    let m (n : ℕ) (t : Set.Icc (0 : ℝ) 1) := ⌊(N n : ℝ) * (t : ℝ)⌋₊
    let b (n : ℕ) (t : Set.Icc (0 : ℝ) 1) := ∑ i ∈ Finset.range (m n t), (x n).1 i
    let clock (n : ℕ) (t : Set.Icc (0 : ℝ) 1) := (b n t : ℝ) / A n
    have hf : Tendsto f atTop (𝓝 p.1) := continuous_fst.continuousAt.tendsto.comp hconv
    have hg : Tendsto g atTop (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hconv
    have hfv := tendsto_iSup_dist_of_tendsto_ofContinuous (f := ⟨p.1, hp.1⟩) hf
    have hgv := tendsto_iSup_dist_of_tendsto_ofContinuous (f := ⟨p.2, hp.2⟩) hg
    have hDf : Tendsto (fun n => |Dbullet n / (A n : ℝ)| * dist (f n) zeroPath)
        atTop (𝓝 0) := by
      simpa using hDbA.abs.mul ((continuous_id.dist continuous_const).continuousAt.tendsto.comp hf)
    have hDi : Tendsto (fun n => (Dcirc n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hDc
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε₄ : ε / 4 > 0 := by positivity
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hp.2) (ε / 4) hε₄
    have hball {a : ℕ → ℝ} (h : Tendsto a atTop (𝓝 0)) {r : ℝ} (hr : 0 < r) :
        ∀ᶠ n in atTop, a n < r :=
      h.eventually (Iio_mem_nhds hr)
    filter_upwards [hA, hDb, hDc.eventually_ge_atTop 1, hmeanν,
      hball hDf (lt_min hδ zero_lt_one), hball hDi hε₄,
      hball hfv hε₄, hball hgv hε₄] with n ha hdb hdc hmean hclock_close hsmall hfa hga
    have hAn : 0 < (A n : ℝ) := by exact_mod_cast ha
    have hclock_eq (t : Set.Icc (0 : ℝ) 1) : clock n t - (t : ℝ) =
        (Dbullet n / (A n : ℝ)) * f n t := by
      simp only [f, H, movingWalkPath, driftPath, realStepPath_apply, coe_mk,
        linearPath, ofContinuous, ContinuousMap.coe_mk, clock, b, m, Nat.cast_sum,
        BGW.Probability.RealWalk.partialSum]
      field_simp
    have hclock (t : Set.Icc (0 : ℝ) 1) : |clock n t - (t : ℝ)| < min δ 1 := by
      have hbd : |f n t| ≤ dist (f n) zeroPath := by
        rw [dist_zeroPath]
        exact le_ciSup ((isBounded_range
          (D.postcomp ⟨abs, continuous_abs⟩ (f n))).bddAbove) t
      rw [hclock_eq, abs_mul]
      exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_lt hclock_close
    have hmem (t : Set.Icc (0 : ℝ) 1) : clock n t ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨by positivity, by
        have h := (abs_lt.mp ((hclock t).trans_le (min_le_right _ _))).2
        linarith [t.2.2]⟩
    let T (t : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 2 := ⟨clock n t, hmem t⟩
    have heval (t : Set.Icc (0 : ℝ) 1) :
        (J n (x n) t).2 = g n (T t) + ((N n : ℝ) * t - m n t) / Dcirc n := by
      have hfloor : ⌊(A n : ℝ) * (T t : ℝ)⌋₊ = b n t := by
        change ⌊(A n : ℝ) * ((b n t : ℝ) / A n)⌋₊ = b n t
        rw [mul_div_cancel₀ _ hAn.ne', Nat.floor_natCast]
      have hl : Dcirc n ≠ 0 := (zero_lt_one.trans_le hdc).ne'
      simp only [hJ, coe_mk, realStepPath_apply, g, V, hfloor, hmean,
        movingWalkPath, driftPath, linearPath, ofContinuous, ContinuousMap.coe_mk,
        Int.cast_sub, Int.cast_natCast, Int.cast_one, BGW.Probability.RealWalk.partialSum]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one, hgrouped, ← Nat.cast_sum, sum_consecutive_blocks]
      dsimp only [m, b]
      field_simp
      ring
    refine (dist_le_iSup_dist _ _).trans_lt (lt_of_le_of_lt (b := 3 * (ε / 4)) ?_ (by linarith))
    apply ciSup_le
    intro t
    change dist (J n (x n) t) (pair (p.1, cut p.2) t) ≤ _
    rw [hpairEval, Prod.dist_eq]
    have hfst : (J n (x n) t).1 = f n t := congrArg Prod.fst (hJ n (x n) t)
    rw [hfst]
    have hfb : dist (f n t) (p.1 t) < ε / 4 :=
      (le_ciSup (bddAbove_range_dist (f n) p.1 (OrderIso.refl _)) t).trans_lt hfa
    have hgb : dist (g n (T t)) (p.2 (T t)) < ε / 4 :=
      (le_ciSup (bddAbove_range_dist (g n) p.2 (OrderIso.refl _)) (T t)).trans_lt hga
    apply max_le (by linarith)
    have hcg : dist (T t) ⟨t, t.2.1, t.2.2.trans (by norm_num)⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact (hclock t).trans_le (min_le_left _ _)
    have hgap₀ : 0 ≤ (N n : ℝ) * (t : ℝ) - m n t :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1))
    have hgap₁ : (N n : ℝ) * (t : ℝ) - m n t < 1 := by
      have := Nat.lt_floor_add_one ((N n : ℝ) * (t : ℝ))
      dsimp [m]
      linarith
    have herr : |((N n : ℝ) * (t : ℝ) - m n t) / Dcirc n| < ε / 4 := by
      rw [abs_of_nonneg (div_nonneg hgap₀ (zero_le_one.trans hdc)), div_eq_mul_inv]
      have hbd := mul_le_mul_of_nonneg_right hgap₁.le (inv_nonneg.mpr (zero_le_one.trans hdc))
      linarith
    have hwhite := huc hcg
    change dist (p.2 (T t)) (cut p.2 t) < ε / 4 at hwhite
    rw [heval]
    calc
      _ ≤ dist (g n (T t) + (((N n : ℝ) * t - m n t) / Dcirc n)) (g n (T t)) +
          dist (g n (T t)) (p.2 (T t)) + dist (p.2 (T t)) (cut p.2 t) :=
        dist_triangle4 _ _ _ _
      _ ≤ _ := by
        rw [Real.dist_eq, add_sub_cancel_left]
        linarith
open scoped BGW.Multitype.TwoType
open BGW.Probability.WeightedBridge (normalizer)

/-- The finite endpoint event for a vector of ordered pairs. -/
def pairSumEvent (m A B : ℕ) : Set (Fin m → ℕ × ℕ) :=
  {x | (∑ i, (x i).1) = A ∧ (∑ i, (x i).2) = B}
private theorem pairSumEvent_mass (Q : ProbabilityMeasure (ℕ × ℕ))
    (w : VertexType → ℕ → ℝ≥0)
    (hQ : ∀ x, (Q : Measure (ℕ × ℕ)) {x} = (twoCoordinateStepWeight w x : ℝ≥0∞))
    (m A B : ℕ) :
    (Measure.pi (fun _ : Fin m => (Q : Measure (ℕ × ℕ)))) (pairSumEvent m A B) =
      (twoCoordinateNormalizer w m A B : ℝ≥0∞) := by
  classical
  let _ : Fintype (pairSumEvent m A B) := by
    change Fintype (TwoCoordinateBridge m A B)
    infer_instance
  rw [← Measure.tsum_indicator_apply_singleton _ _ (Set.to_countable _).measurableSet]
  simp_rw [Measure.pi_singleton, hQ]
  rw [← tsum_subtype (pairSumEvent m A B), tsum_fintype]
  simp only [twoCoordinateNormalizer, ENNReal.ofNNReal_finsetSum,
    twoCoordinateWeight, ENNReal.ofNNReal_finsetProd]
  rfl
private theorem measure_map_append (Q : ProbabilityMeasure (ℕ × ℕ)) (m k : ℕ) :
    Measure.map (fun p : (Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ) => Fin.append p.1 p.2)
      ((Measure.pi (fun _ : Fin m => (Q : Measure (ℕ × ℕ)))).prod
        (Measure.pi (fun _ : Fin k => (Q : Measure (ℕ × ℕ))))) =
      Measure.pi (fun _ : Fin (m + k) => (Q : Measure (ℕ × ℕ))) := by
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he :
      (fun q : (Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ) => Fin.append q.1 q.2) ⁻¹' {p} =
      {fun i : Fin m => p (Fin.castAdd k i)} ×ˢ {fun i : Fin k => p (Fin.natAdd m i)} := by
    ext q
    simp only [mem_preimage, mem_singleton_iff, mem_prod]
    constructor
    · intro h
      exact ⟨funext fun i => by simpa using congrFun h (Fin.castAdd k i),
        funext fun i => by simpa using congrFun h (Fin.natAdd m i)⟩
    · rintro ⟨h, hj⟩
      rw [h, hj, Fin.append_castAdd_natAdd]
  rw [he, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton, Measure.pi_singleton,
    Fin.prod_univ_add]
/-- The projected bridge law is the conditioned finite product of prefix and suffix rows. -/
theorem finiteBridge_prefix (Q : ProbabilityMeasure (ℕ × ℕ))
    (w : VertexType → ℕ → ℝ≥0)
    (hQ : ∀ x, (Q : Measure (ℕ × ℕ)) {x} = (twoCoordinateStepWeight w x : ℝ≥0∞))
    {m N A B : ℕ} (hm : m ≤ N) (hpos : 0 < twoCoordinateNormalizer w N A B) :
    letI : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
    Measure.map (fun p : TwoCoordinateBridge N A B => fun i : Fin m => p.val (Fin.castLE hm i))
      (twoCoordinateLaw w N A B hpos).toMeasure =
      (Measure.pi (fun _ : Fin m => (Q : Measure (ℕ × ℕ)))).withDensity (fun p =>
        let h := ∑ i, (p i).1
        let j := ∑ i, (p i).2
        if h ≤ A ∧ j ≤ B then
          (twoCoordinateNormalizer w (N - m) (A - h) (B - j) : ℝ≥0∞) /
            (twoCoordinateNormalizer w N A B : ℝ≥0∞)
        else 0) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  dsimp only
  let _ : MeasurableSpace (TwoCoordinateBridge (m + k) A B) := ⊤
  let S := pairSumEvent (m + k) A B
  let P := Measure.pi (fun _ : Fin m => (Q : Measure (ℕ × ℕ)))
  let R := Measure.pi (fun _ : Fin k => (Q : Measure (ℕ × ℕ)))
  let T := Measure.pi (fun _ : Fin (m + k) => (Q : Measure (ℕ × ℕ)))
  let Z : ℝ≥0∞ := twoCoordinateNormalizer w (m + k) A B
  let app (p : (Fin m → ℕ × ℕ) × (Fin k → ℕ × ℕ)) := Fin.append p.1 p.2
  have happ : Measurable app := measurable_of_countable _
  have hS : MeasurableSet S := (Set.to_countable _).measurableSet
  have hbridge :
      Measure.map (fun p : TwoCoordinateBridge (m + k) A B => p.val)
        (twoCoordinateLaw w (m + k) A B hpos).toMeasure = Z⁻¹ • T.restrict S := by
    apply Measure.ext_of_singleton
    intro p
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
      Measure.smul_apply, Measure.restrict_apply (measurableSet_singleton _)]
    by_cases hp : p ∈ S
    · let q : TwoCoordinateBridge (m + k) A B := ⟨p, hp⟩
      have hpre : (fun p : TwoCoordinateBridge (m + k) A B => p.val) ⁻¹' {p} = {q} := by
        ext x
        change x.val = p ↔ x = q
        constructor
        · intro h
          apply Subtype.ext
          exact h
        · intro h
          exact congrArg (fun y : TwoCoordinateBridge (m + k) A B => y.val) h
      rw [hpre, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Set.singleton_inter_of_mem hp, twoCoordinateLaw_apply, Measure.pi_singleton]
      simp only [hQ, twoCoordinateWeight, ENNReal.ofNNReal_finsetProd, div_eq_mul_inv]
      exact mul_comm _ _
    · have hpre : (fun p : TwoCoordinateBridge (m + k) A B => p.val) ⁻¹' {p} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact hp ((Set.mem_singleton_iff.mp hq) ▸ q.property)
      simp [hpre, Set.singleton_inter_of_notMem hp]
  let pre (p : Fin (m + k) → ℕ × ℕ) (i : Fin m) := p (Fin.castAdd k i)
  have hpre : Measurable pre := measurable_of_countable _
  let val (p : TwoCoordinateBridge (m + k) A B) := p.val
  have hval : Measurable val := measurable_of_countable _
  have hbridge' : Measure.map val (twoCoordinateLaw w (m + k) A B hpos).toMeasure =
      Z⁻¹ • T.restrict S := hbridge
  have hcompose : (fun p : TwoCoordinateBridge (m + k) A B => fun i : Fin m =>
      p.val (Fin.castLE hm i)) = pre ∘ val := rfl
  have happLaw : Measure.map app (P.prod R) = T := measure_map_append Q m k
  rw [hcompose, ← Measure.map_map hpre hval, hbridge',
    Measure.map_smul _ hpre.aemeasurable, ← happLaw, Measure.restrict_map happ hS,
    Measure.map_map hpre happ]
  apply Measure.ext_of_singleton
  intro p
  rw [Measure.smul_apply, Measure.map_apply (hpre.comp happ) (measurableSet_singleton _),
    Measure.restrict_apply ((hpre.comp happ) (measurableSet_singleton _)),
    withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  let H := ∑ i, (p i).1
  let J := ∑ i, (p i).2
  let Suffix : Set (Fin k → ℕ × ℕ) :=
    {q | H + (∑ i, (q i).1) = A ∧ J + (∑ i, (q i).2) = B}
  have he : (pre ∘ app) ⁻¹' {p} ∩ app ⁻¹' S = {p} ×ˢ Suffix := by
    ext q
    have hfirst : pre (app q) = q.1 := funext fun i => Fin.append_left _ _ _
    simp only [Set.mem_inter_iff, Set.mem_preimage, Function.comp_apply, hfirst,
      Set.mem_singleton_iff, Set.mem_prod]
    refine and_congr_right fun h => ?_
    change ((∑ i, (Fin.append q.1 q.2 i).1) = A ∧
      (∑ i, (Fin.append q.1 q.2 i).2) = B) ↔ _
    simp only [h, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rfl
  rw [he, Measure.prod_prod]
  change Z⁻¹ * (P {p} * R Suffix) =
    (if H ≤ A ∧ J ≤ B then _ else 0) * P {p}
  rw [Nat.add_sub_cancel_left]
  by_cases h : H ≤ A ∧ J ≤ B
  · have hs : Suffix = pairSumEvent k (A - H) (B - J) := by
      ext q
      change (_ + _ = _ ∧ _ + _ = _) ↔ (_ = _ - _ ∧ _ = _ - _)
      obtain ⟨ha, hb⟩ := h
      omega
    rw [hs, ite_eq_left h, pairSumEvent_mass Q w hQ]
    rw [div_eq_mul_inv]
    ac_rfl
  · have hs : Suffix = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q hq
      exact h ⟨(Nat.le_add_right _ _).trans_eq hq.1, (Nat.le_add_right _ _).trans_eq hq.2⟩
    simp [hs, h]
/-- Pushing forward a density that depends only on the image. -/
theorem map_density_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure X) {F : X → Y} (hF : Measurable F)
    {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    Measure.map F (P.withDensity (ρ ∘ F)) = (P.map F).withDensity ρ := by
  ext s hs
  rw [Measure.map_apply hF hs, withDensity_apply _ (hF hs), withDensity_apply _ hs,
    Measure.restrict_map hF hs, lintegral_map hρ hF]
  rfl

/-- Zero extension of two-coordinate steps. -/
def extendPair {m : ℕ} (p : Fin m → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  (extendIncrements (fun k => (p k).1) i, extendIncrements (fun k => (p k).2) i)

/-- Evaluation before the length of the prefix recovers the given step. -/
theorem extendPair_apply {m i : ℕ} (p : Fin m → ℕ × ℕ) (hi : i < m) :
    extendPair p i = p ⟨i, hi⟩ := by
  simp [extendPair, extendIncrements, hi]

/-- A prefix observation that only uses steps before the cut has the same finite-row law. -/
theorem density_of_finite_prefix {X : Type*} [MeasurableSpace X]
    (Q : ProbabilityMeasure (ℕ × ℕ)) (w : VertexType → ℕ → ℝ≥0)
    (hQ : ∀ x, (Q : Measure (ℕ × ℕ)) {x} = (twoCoordinateStepWeight w x : ℝ≥0∞))
    {m N A B : ℕ} (hm : m ≤ N) (hpos : 0 < twoCoordinateNormalizer w N A B)
    (G : (ℕ → ℕ × ℕ) → X)
    (hpre : ∀ x y, (∀ i < m, x i = y i) → G x = G y)
    (ρ : X → ℝ≥0∞) (hρ : Measurable ρ)
    (he : ∀ x, ρ (G x) = if (∑ i ∈ Finset.range m, (x i).1) ≤ A ∧
        (∑ i ∈ Finset.range m, (x i).2) ≤ B then
      (twoCoordinateNormalizer w (N - m)
        (A - ∑ i ∈ Finset.range m, (x i).1)
        (B - ∑ i ∈ Finset.range m, (x i).2) : ℝ≥0∞) /
        (twoCoordinateNormalizer w N A B : ℝ≥0∞)
      else 0) :
    letI : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
    Measure.map (fun p : TwoCoordinateBridge N A B => G (extendPair p.val))
      (twoCoordinateLaw w N A B hpos).toMeasure =
      ((Measure.infinitePi (fun _ : ℕ => (Q : Measure (ℕ × ℕ)))).map G).withDensity ρ := by
  let _ : MeasurableSpace (TwoCoordinateBridge N A B) := ⊤
  let F (p : Fin m → ℕ × ℕ) := G (extendPair p)
  let U (p : TwoCoordinateBridge N A B) (i : Fin m) := p.val (Fin.castLE hm i)
  have hF : Measurable F := measurable_of_countable _
  have hU : Measurable U := measurable_of_countable _
  have hbridge : (fun p : TwoCoordinateBridge N A B => G (extendPair p.val)) = F ∘ U := by
    funext p
    apply hpre
    intro i hi
    rw [extendPair_apply _ (hi.trans_le hm)]
    exact (extendPair_apply (U p) hi).symm
  have hwalk : G = F ∘ prefixVector m := by
    funext x
    apply hpre
    intro i hi
    exact (extendPair_apply (prefixVector m x) hi).symm
  rw [hbridge, ← Measure.map_map hF hU, hwalk, ← Measure.map_map hF (measurable_prefix m),
    map_prefix, ← map_density_comp _ hF hρ, finiteBridge_prefix Q w hQ hm hpos]
  congr 1
  congr 1
  funext p
  have hp {f : ℕ × ℕ → ℕ} :
      (∑ i ∈ Finset.range m, f (extendPair p i)) = ∑ i, f (p i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [extendPair_apply p i.isLt]
  simpa only [F, Function.comp_apply, hp] using (he (extendPair p)).symm
private noncomputable def signedMass (ν : PMF ℕ) (k : ℕ) (z : ℤ) : ℝ :=
  if z < 0 then 0 else (normalizer (stepWeights ν) k z.toNat : ℝ)

private theorem tendsto_scaled_mass {ν : ℕ → PMF ℕ} {L k : ℕ → ℕ} {m D : ℕ → ℝ}
    {z : ℕ → ℤ} {v y : ℝ} (hllt : UniformRowNormalizerGaussianLLT ν L m D)
    (hL : ∀ᶠ n in atTop, 0 < L n)
    (hv : 0 < v) (hv₂ : v < 2)
    (hk : Tendsto (fun n => (k n : ℝ) / L n) atTop (𝓝 v))
    (hz : Tendsto (fun n => ((z n : ℝ) - k n * m n) / D n) atTop (𝓝 y)) :
    Tendsto (fun n => D n * signedMass (ν n) (k n) (z n)) atTop (𝓝 (normalDensity v y)) := by
  have hφ := tendsto_normalDensity hv hk hz
  have herror : Tendsto (fun n => D n * signedMass (ν n) (k n) (z n) -
      normalDensity ((k n : ℝ) / L n) (((z n : ℝ) - k n * m n) / D n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hL, hk.eventually_const_le (show v / 2 < v by linarith),
      hk.eventually_le_const hv₂, hllt (v / 2) ε (by positivity) hε] with n hLn hlow hhigh h
    have hLreal : 0 < (L n : ℝ) := by exact_mod_cast hLn
    simpa only [signedMass, Real.dist_eq, sub_zero] using
      h (k n) ((le_div_iff₀ hLreal).mp hlow) ((div_le_iff₀ hLreal).mp hhigh) (z n)
  simpa only [zero_add, sub_add_cancel] using herror.add hφ

/-- Product of the two Gaussian bridge prefix densities evaluated at the terminal vector. -/
noncomputable def gaussianPairDensity (a : ℝ) (q : ℝ × ℝ) : ℝ :=
  prefixDensity 1 a q.1 * prefixDensity 1 a q.2
private theorem prefixDensity_eq_ratio {a : ℝ} (ha : a ≤ 1) (x : ℝ) :
    prefixDensity 1 a x = normalDensity (1 - a) (-x) / normalDensity 1 0 := by
  have h : 0 ≤ 1 - a := sub_nonneg.mpr ha
  have he (v : ℝ) (hv : 0 ≤ v) (y : ℝ) :
      gaussianPDFReal 0 (BGW.ContinuumTrees.BrownianD.variance 1 v) y = normalDensity v y := by
    have hvar : (BGW.ContinuumTrees.BrownianD.variance 1 v : ℝ) = v := by
      change ((1 : ℝ≥0) ^ 2 * Real.toNNReal v : ℝ≥0).val = v
      rw [one_pow, one_mul]
      exact Real.coe_toNNReal _ hv
    rw [gaussianPDFReal_def, normalDensity, div_eq_mul_inv]
    change (Real.sqrt (2 * Real.pi * ↑(BGW.ContinuumTrees.BrownianD.variance 1 v)))⁻¹ *
      Real.exp (-(y - 0) ^ 2 / (2 * ↑(BGW.ContinuumTrees.BrownianD.variance 1 v))) = _
    rw [hvar, sub_zero, mul_comm]
  rw [prefixDensity, he _ h, he _ zero_le_one]

/-- The suffix LLTs give the product density along a convergent sequence of walk endpoints. -/
theorem tendsto_suffix_ratio (μ ν : ℕ → PMF ℕ) (N A : ℕ → ℕ) (Db Dc : ℕ → ℝ)
    (hN : ∀ n, 0 < N n) (hNinf : Tendsto N atTop atTop) (hA : ∀ᶠ n in atTop, 0 < A n)
    (hDb : ∀ᶠ n in atTop, 0 < Db n) (hDc : Tendsto Dc atTop atTop)
    (hDbA : Tendsto (fun n => Db n / (A n : ℝ)) atTop (𝓝 0))
    (hmesh : Tendsto (fun n => (A n : ℝ) / (N n * Db n)) atTop (𝓝 0))
    (hB : UniformRowNormalizerGaussianLLT μ N (fun n => (A n : ℝ) / N n) Db)
    (hW : UniformRowNormalizerGaussianLLT ν A (fun n => (N n : ℝ) / A n) Dc)
    {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) {q : ℕ → ℝ × ℝ} {y : ℝ × ℝ}
    (hq : Tendsto q atTop (𝓝 y)) (H J : ℕ → ℕ)
    (hgrid : ∀ᶠ n in atTop,
      a * A n + Db n * (q n).1 = H n ∧
        (⌊(N n : ℝ) * a⌋₊ : ℝ) + (N n : ℝ) / A n * Db n * (q n).1 +
          Dc n * (q n).2 = J n) :
    Tendsto (fun n =>
      let m := ⌊(N n : ℝ) * a⌋₊
      if H n ≤ A n ∧ J n ≤ N n - 1 then
        (normalizer (stepWeights (μ n)) (N n - m) (A n - H n) : ℝ) *
          (normalizer (stepWeights (ν n)) (A n - H n) (N n - 1 - J n) : ℝ) /
          ((normalizer (stepWeights (μ n)) (N n) (A n) : ℝ) *
            (normalizer (stepWeights (ν n)) (A n) (N n - 1) : ℝ))
      else 0) atTop (𝓝 (gaussianPairDensity a y)) := by
  let m (n : ℕ) := ⌊(N n : ℝ) * a⌋₊
  let err (n : ℕ) := (N n : ℝ) * a - m n
  have herr (n : ℕ) : 0 ≤ err n ∧ err n < 1 := by
    have h₀ := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N n)) ha)
    have h₁ := Nat.lt_floor_add_one ((N n : ℝ) * a)
    exact ⟨sub_nonneg.mpr h₀, by dsimp [err, m]; linarith⟩
  have hmul {c : ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
      Tendsto (fun n => (err n - c) * d n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero (fun n => abs_nonneg _) _ (by simpa using hd.abs.const_mul (1 + |c|))
    intro n
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (by rw [abs_of_nonneg (herr n).1]; linarith [(herr n).2]))
      (abs_nonneg _)
  have hq₁ := continuous_fst.continuousAt.tendsto.comp hq
  have hq₂ := continuous_snd.continuousAt.tendsto.comp hq
  have hH : Tendsto (fun n => (H n : ℝ) / A n) atTop (𝓝 a) := by
    apply (show Tendsto (fun n => a + Db n / (A n : ℝ) * (q n).1) atTop (𝓝 a) by
      simpa using (hDbA.mul hq₁).const_add a).congr'
    filter_upwards [hA, hgrid] with n han hg
    have hA' : (A n : ℝ) ≠ 0 := by exact_mod_cast han.ne'
    rw [← hg.1]
    field_simp
  have hHA : ∀ᶠ n in atTop, H n ≤ A n := by
    filter_upwards [hA, hH.eventually_le_const ha₁] with n han hn
    have hA' : 0 < (A n : ℝ) := by exact_mod_cast han
    exact_mod_cast (div_le_one hA').mp hn
  have hm (n : ℕ) : m n ≤ N n := by
    simpa [m] using Nat.floor_mono (mul_le_mul_of_nonneg_left ha₁.le (Nat.cast_nonneg (N n)))
  have hrm : Tendsto (fun n => (m n : ℝ) / N n) atTop (𝓝 a) := by
    simpa only [m, Function.comp_def, mul_comm a] using
      (tendsto_nat_floor_mul_div_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hNinf)
  have hvB : Tendsto (fun n => ((N n - m n : ℕ) : ℝ) / N n) atTop (𝓝 (1 - a)) := by
    apply (tendsto_const_nhds.sub hrm).congr
    intro n
    rw [Nat.cast_sub (hm n), sub_div, div_self (by exact_mod_cast (hN n).ne')]
  have hvW : Tendsto (fun n => ((A n - H n : ℕ) : ℝ) / A n) atTop (𝓝 (1 - a)) := by
    apply (tendsto_const_nhds.sub hH).congr'
    filter_upwards [hA, hHA] with n han hh
    rw [Nat.cast_sub hh, sub_div, div_self (by exact_mod_cast han.ne')]
  let z (n : ℕ) : ℤ := (N n - 1 : ℕ) - (J n : ℤ)
  have hDc₀ := hDc.eventually_ge_atTop 1
  have hi : Tendsto (fun n => (Dc n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hDc
  have hzB : Tendsto (fun n => (((A n - H n : ℕ) : ℤ) -
      (N n - m n : ℕ) * ((A n : ℝ) / N n)) / Db n) atTop (𝓝 (-y.1)) := by
    apply (show Tendsto (fun n => -(q n).1 - (err n - 0) *
        ((A n : ℝ) / (N n * Db n))) atTop (𝓝 (-y.1)) by
      simpa using hq₁.neg.sub (hmul (c := 0) hmesh)).congr'
    filter_upwards [hHA, hDb, hgrid] with n hh hd hg
    have hn : (N n : ℝ) ≠ 0 := by exact_mod_cast (hN n).ne'
    push_cast [Nat.cast_sub hh, Nat.cast_sub (hm n)]
    rw [← hg.1]
    dsimp [err]
    field_simp
    ring
  have hzW : Tendsto (fun n => ((z n : ℝ) -
      (A n - H n : ℕ) * ((N n : ℝ) / A n)) / Dc n) atTop (𝓝 (-y.2)) := by
    apply (show Tendsto (fun n => -(q n).2 + (err n - 1) * (Dc n)⁻¹) atTop (𝓝 (-y.2)) by
      simpa using hq₂.neg.add (hmul hi)).congr'
    filter_upwards [hHA, hA, hDc₀, hgrid] with n hh han hd hg
    have hA' : (A n : ℝ) ≠ 0 := by exact_mod_cast han.ne'
    have hd' : Dc n ≠ 0 := (zero_lt_one.trans_le hd).ne'
    dsimp [z, err]
    push_cast [Nat.cast_sub hh, Nat.cast_sub (hN n)]
    rw [← hg.1, ← hg.2]
    dsimp [m]
    field_simp
    ring
  have hN' : ∀ᶠ n in atTop, 0 < N n := Eventually.of_forall hN
  have hratio {L : ℕ → ℕ} (hL : ∀ᶠ n in atTop, 0 < L n) :
      Tendsto (fun n => (L n : ℝ) / L n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hL] with n hn
    exact (div_self (by exact_mod_cast hn.ne')).symm
  have hsiteB : Tendsto (fun n => (((A n : ℤ) : ℝ) - N n * ((A n : ℝ) / N n)) / Db n)
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    simp [mul_div_cancel₀ _ (show (N n : ℝ) ≠ 0 by exact_mod_cast (hN n).ne')]
  have hsiteW : Tendsto (fun n => ((((N n - 1 : ℕ) : ℤ) : ℝ) -
      A n * ((N n : ℝ) / A n)) / Dc n) atTop (𝓝 0) := by
    apply (show Tendsto (fun n => (-1 : ℝ) * (Dc n)⁻¹) atTop (𝓝 0) by
      simpa using hi.const_mul (-1)).congr'
    filter_upwards [hA] with n han
    have hn : 1 ≤ N n := hN n
    push_cast [Nat.cast_sub hn]
    rw [mul_div_cancel₀ _ (show (A n : ℝ) ≠ 0 by exact_mod_cast han.ne'), div_eq_mul_inv]
    ring
  have hleft := tendsto_scaled_mass hB hN' (sub_pos.mpr ha₁) (by linarith) hvB hzB
  have hright := tendsto_scaled_mass hW hA (sub_pos.mpr ha₁) (by linarith) hvW hzW
  have hbaseB := tendsto_scaled_mass hB hN' zero_lt_one (by norm_num) (hratio hN') hsiteB
  have hbaseW := tendsto_scaled_mass hW hA zero_lt_one (by norm_num) (hratio hA) hsiteW
  have hφ : normalDensity 1 0 ≠ 0 := (normalDensity_pos zero_lt_one 0).ne'
  rw [gaussianPairDensity, prefixDensity_eq_ratio ha₁.le, prefixDensity_eq_ratio ha₁.le,
    div_mul_div_comm]
  apply ((hleft.mul hright).div (hbaseB.mul hbaseW) (mul_ne_zero hφ hφ)).congr'
  filter_upwards [hHA, hDb, hDc₀] with n hh hd hdc
  have hmass (θ : PMF ℕ) (k l : ℕ) :
      signedMass θ k (l : ℤ) = (normalizer (stepWeights θ) k l : ℝ) := by
    rw [signedMass, ite_eq_right (not_lt.mpr (Int.natCast_nonneg l)), Int.toNat_natCast]
  simp only [Pi.div_apply, hmass]
  unfold signedMass
  by_cases hj : J n ≤ N n - 1
  · have hz : ¬ z n < 0 := by dsimp [z]; omega
    have hcast : (z n).toNat = N n - 1 - J n := by dsimp [z]; omega
    rw [ite_eq_left (And.intro hh hj), ite_eq_right hz, hcast]
    field_simp
    rw [mul_comm]
  · have hz : z n < 0 := by dsimp [z]; omega
    simp [hh, hj, hz]

/-- Continuous postcomposition commutes with taking prefix laws. -/
theorem map_restrict_postcomp (P : ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (a : ℝ≥0) (ha : a ≤ 1) (f : C(ℝ × ℝ, ℝ)) :
    ((P.map (BGW.Skorokhod.restrict (E := ℝ × ℝ)
      (show (a : ℝ) ≤ 1 by exact_mod_cast ha))).map (D.postcomp f)) =
      prefixLaw (P.map (D.postcomp f)) a ha := by
  have hle : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  have hv := measurable_restrict_of_nonneg (E := ℝ × ℝ) a.coe_nonneg hle
  have hs := measurable_restrict_of_nonneg (E := ℝ) a.coe_nonneg hle
  have hf₀ : Measurable (D.postcomp (T := (a : ℝ)) f) := D.measurable_postcomp _
  have hf₁ : Measurable (D.postcomp (T := 1) f) := D.measurable_postcomp _
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, prefixLaw,
    Measure.map_map hf₀ hv, Measure.map_map hs hf₁]
  rfl

/-- Weak convergence of probability laws reweighted by densities converging on their supports. -/
theorem tendsto_density_on {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {P R : ℕ → ProbabilityMeasure S}
    {Q L : ProbabilityMeasure S} (hP : Tendsto P atTop (𝓝 Q))
    (w : ℕ → S → ℝ≥0∞) (v : S → ℝ≥0∞)
    (hw : ∀ n, Measurable (w n)) (hv : Measurable v)
    (hR : ∀ᶠ n in atTop, (R n).toMeasure = (P n).toMeasure.withDensity (w n))
    (hL : L.toMeasure = Q.toMeasure.withDensity v)
    (G : ℕ → Set S) (hG : ∀ n, MeasurableSet (G n))
    (hPG : ∀ n, ∀ᵐ x ∂(P n : Measure S), x ∈ G n)
    (hweight : ∀ (x : ℕ → S) (y : S), Tendsto x atTop (𝓝 y) → (∀ n, x n ∈ G n) →
      Tendsto (fun n => w n (x n)) atTop (𝓝 (v y))) :
    Tendsto R atTop (𝓝 L) := by
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hP
  have hXG : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ n, X n ω ∈ G n := by
    apply ae_all_iff.mpr
    intro n
    apply (ae_map_iff (hXm n).aemeasurable (hG n)).mp
    rw [hXlaw n]
    exact hPG n
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat'
  intro U hU
  let f (n : ℕ) (ω : unitInterval) := U.indicator (w n) (X n ω)
  let g (ω : unitInterval) := U.indicator v (Y ω)
  have hfm (n : ℕ) : Measurable (f n) :=
    ((hw n).indicator hU.measurableSet).comp (hXm n)
  have hpoint : ∀ᵐ ω ∂(volume : Measure unitInterval),
      g ω ≤ liminf (fun n => f n ω) atTop := by
    filter_upwards [hXY, hXG] with ω hω hgood
    by_cases hy : Y ω ∈ U
    · have he : ∀ᶠ n in atTop, X n ω ∈ U := hω.eventually (hU.mem_nhds hy)
      have ht := (hweight (fun n => X n ω) (Y ω) hω hgood).congr'
        (he.mono fun n hn => (Set.indicator_of_mem hn (w n)).symm)
      simpa only [g, Set.indicator_of_mem hy] using ht.liminf_eq.ge
    · simp only [g, Set.indicator_of_notMem hy, zero_le]
  have hsrc : ∀ᶠ n in atTop, (∫⁻ ω, f n ω ∂volume) = (R n).toMeasure U := by
    filter_upwards [hR] with n hn
    rw [hn, withDensity_apply _ hU.measurableSet, ← lintegral_indicator hU.measurableSet,
      ← hXlaw n, lintegral_map ((hw n).indicator hU.measurableSet) (hXm n)]
  have htgt : (∫⁻ ω, g ω ∂volume) = L.toMeasure U := by
    rw [hL, withDensity_apply _ hU.measurableSet, ← lintegral_indicator hU.measurableSet,
      ← hYlaw, lintegral_map (hv.indicator hU.measurableSet) hYm]
  calc
    L.toMeasure U = ∫⁻ ω, g ω ∂volume := htgt.symm
    _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂volume := lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂volume) atTop := lintegral_liminf_le hfm
    _ = liminf (fun n => (R n).toMeasure U) atTop := liminf_congr hsrc
/-- Restricting paired paths commutes with independent scalar restriction. -/
theorem map_pair_restrict (P : ProbabilityMeasure (D 1 ℝ))
    {a : ℝ≥0} (ha : a ≤ 1) (pair : {T : ℝ} → D T ℝ × D T ℝ → D T (ℝ × ℝ))
    (hm : ∀ T, Measurable (pair (T := T)))
    (he : ∀ T p t, pair (T := T) p t = (p.1 t, p.2 t)) :
    let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ) (show (a : ℝ) ≤ 1 by exact_mod_cast ha)
    (((P.prod P).map pair).map cut : Measure (D (a : ℝ) (ℝ × ℝ))) =
      Measure.map pair (((prefixLaw P a ha : Measure (D (a : ℝ) ℝ))).prod
        (prefixLaw P a ha : Measure (D (a : ℝ) ℝ))) := by
  dsimp only
  let hle : (a : ℝ) ≤ 1 := by exact_mod_cast ha
  let r := BGW.Skorokhod.restrict (E := ℝ) hle
  let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ) hle
  have hr : Measurable r := measurable_restrict_of_nonneg a.coe_nonneg hle
  have hc : Measurable cut := measurable_restrict_of_nonneg a.coe_nonneg hle
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod, prefixLaw]
  change Measure.map cut (Measure.map pair ((P : Measure (D 1 ℝ)).prod P)) =
    Measure.map pair ((Measure.map r (P : Measure (D 1 ℝ))).prod (Measure.map r P))
  have hp : Measurable (Prod.map r r) :=
    (hr.comp measurable_fst).prodMk (hr.comp measurable_snd)
  rw [Measure.map_map hc (hm 1), Measure.map_prod_map _ _ hr hr, Measure.map_map (hm _) hp]
  congr 1
  funext p
  apply Skorokhod.ext
  intro t
  change pair p ⟨t, t.2.1, t.2.2.trans hle⟩ = pair (Prod.map r r p) t
  rw [he, he]
  rfl
/-- The paired Gaussian bridge prefix has the product of the scalar Gaussian densities. -/
theorem paired_gaussian_density {a : ℝ≥0} (ha : a < 1)
    (pair : {T : ℝ} → D T ℝ × D T ℝ → D T (ℝ × ℝ))
    (hm : ∀ T, Measurable (pair (T := T)))
    (he : ∀ T p t, pair (T := T) p t = (p.1 t, p.2 t)) :
    let cut := BGW.Skorokhod.restrict (E := ℝ × ℝ)
      (show (a : ℝ) ≤ 1 by exact_mod_cast ha.le)
    (((((bridgeD 1).prod (bridgeD 1)).map pair).map cut) : Measure (D (a : ℝ) (ℝ × ℝ))) =
      (((((wienerD 1 1).prod (wienerD 1 1)).map pair).map cut) :
        Measure (D (a : ℝ) (ℝ × ℝ))).withDensity
          (fun x => ENNReal.ofReal (gaussianPairDensity a (x ⟨a, a.coe_nonneg, le_rfl⟩))) := by
  dsimp only
  rw [map_pair_restrict (bridgeD 1) ha.le pair hm he,
    map_pair_restrict (wienerD 1 1) ha.le pair hm he]
  have ha' : (a : ℝ) < 1 := by exact_mod_cast ha
  have hw : prefixLaw (wienerD 1 1) a ha.le = wienerD 1 a :=
    map_wiener_restrict a.coe_nonneg ha'.le
  have hb : (prefixLaw (bridgeD 1) a ha.le : Measure (D (a : ℝ) ℝ)) =
      (wienerD 1 a : Measure (D (a : ℝ) ℝ)).withDensity
        (fun f => ENNReal.ofReal (prefixDensity 1 a (f ⟨a, a.coe_nonneg, le_rfl⟩))) :=
    (ProbabilityMeasure.toMeasure_map _).trans
      (map_restrict_bridgeD_eq_withDensity one_ne_zero a.coe_nonneg ha')
  rw [hw, hb]
  let e : Set.Icc 0 (a : ℝ) := ⟨a, a.coe_nonneg, le_rfl⟩
  have hp : Measurable (fun x : ℝ => prefixDensity 1 a x) := by fun_prop [prefixDensity]
  let ρ (f : D (a : ℝ) ℝ) := ENNReal.ofReal (prefixDensity 1 a (f e))
  let v (x : D (a : ℝ) (ℝ × ℝ)) := ENNReal.ofReal (gaussianPairDensity a (x e))
  have hs : Measurable ρ := ENNReal.measurable_ofReal.comp (hp.comp (measurable_eval e))
  have hv : Measurable v :=
    ENNReal.measurable_ofReal.comp ((hp.comp (measurable_eval e).fst).mul
      (hp.comp (measurable_eval e).snd))
  let P : Measure (D (a : ℝ) ℝ) := wienerD 1 a
  change Measure.map pair ((P.withDensity ρ).prod (P.withDensity ρ)) =
    (Measure.map pair (P.prod P)).withDensity v
  have hρ : (fun p : D (a : ℝ) ℝ × D (a : ℝ) ℝ => ρ p.1 * ρ p.2) = v ∘ pair := by
    funext p
    change _ = ENNReal.ofReal (gaussianPairDensity a (pair p e))
    rw [he, gaussianPairDensity, ENNReal.ofReal_mul]
    exact div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  rw [prod_withDensity hs hs, hρ, map_density_comp _ (hm _) hv]
/-- The restriction map is continuous almost surely under paired Wiener measure. -/
theorem ae_continuousAt_pair_restrict {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (pair : D 1 ℝ × D 1 ℝ → D 1 (ℝ × ℝ)) (hm : Measurable pair)
    (he : ∀ p t, pair p t = (p.1 t, p.2 t)) :
    ∀ᵐ x ∂((((wienerD 1 1).prod (wienerD 1 1)).map pair) : Measure (D 1 (ℝ × ℝ))),
      ContinuousAt (BGW.Skorokhod.restrict ha₁) x := by
  let P := (wienerD 1 1 : Measure (D 1 ℝ))
  let C := Set.range (ofContinuous : C(Set.Icc (0 : ℝ) 1, ℝ × ℝ) → D 1 (ℝ × ℝ))
  have hC : MeasurableSet C :=
    measurableSet_range_of_continuous_injective lipschitzWith_one_ofContinuous.continuous
      (fun _ _ h => ContinuousMap.ext fun t => congrArg (fun x : D 1 (ℝ × ℝ) => x t) h)
  suffices h : ∀ᵐ x ∂(Measure.map pair (P.prod P)), x ∈ C by
    simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
    filter_upwards [h] with x hx
    obtain ⟨f, rfl⟩ := hx
    exact continuousAt_restrict ha ha₁ f.continuous.continuousAt
  apply (ae_map_iff hm.aemeasurable hC).mpr
  filter_upwards [(measurePreserving_fst (μ := P) (ν := P)).quasiMeasurePreserving.ae
      (ae_mem_range_ofContinuous_wienerD 1 1),
    (measurePreserving_snd (μ := P) (ν := P)).quasiMeasurePreserving.ae
      (ae_mem_range_ofContinuous_wienerD 1 1)] with p hp hq
  obtain ⟨f, hf⟩ := hp
  obtain ⟨g, hg⟩ := hq
  exact ⟨⟨_, f.continuous.prodMk g.continuous⟩,
    Skorokhod.ext fun t => by rw [he, ← hf, ← hg]; rfl⟩
/-- The two terminal estimates may be taken on one common window. -/
theorem combine_terminal_windows {ε η : ℝ} (P Q : ℕ → Measure (D 1 ℝ))
    (hP : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      P n (windowExceed (1 - δ) ε) < ENNReal.ofReal η)
    (hQ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      Q n (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      P n (windowExceed (1 - δ) ε) < ENNReal.ofReal η ∧
      Q n (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  obtain ⟨d, hd, hp⟩ := hP
  obtain ⟨e, he, hq⟩ := hQ
  refine ⟨min d e, ⟨lt_min hd.1 he.1, (min_le_left _ _).trans_lt hd.2⟩, ?_⟩
  have hmono {x y : ℝ} (h : x ≤ y) : windowExceed (T := 1) (1 - x) ε ⊆
      windowExceed (1 - y) ε := fun _ ⟨t, ht, hε⟩ =>
    ⟨t, (sub_le_sub_left h 1).trans ht, hε⟩
  filter_upwards [hp, hq] with n hp hq
  exact ⟨(measure_mono (hmono (min_le_left _ _))).trans_lt hp,
    (measure_mono (hmono (min_le_right _ _))).trans_lt hq⟩
/-- The extended pair bridge is formed by grouping the two finite scalar bridges. -/
theorem map_extended_grouped_bridges (w : VertexType → ℕ → ℝ≥0) (N A B : ℕ)
    (hpos : 0 < twoCoordinateNormalizer w N A B)
    (hBlack : 0 < normalizer (w .even) N A) (hWhite : 0 < normalizer (w .odd) A B)
    (grouped : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ × ℕ)
    (hgrouped : ∀ ω i, grouped ω i = (ω.1 i, ∑ j ∈ Finset.range (ω.1 i),
      ω.2 ((∑ k ∈ Finset.range i, ω.1 k) + j))) :
    (twoCoordinateLaw w N A B hpos).map (fun p => extendPair p.val) =
      (BGW.Probability.WeightedBridge.law (w .even) N A hBlack).bind
        (fun b => (BGW.Probability.WeightedBridge.law (w .odd) A B hWhite).map
          (fun c => grouped (extendIncrements b.val, extendIncrements c.val))) := by
  rw [grouped_bridge_law w N A B hpos hBlack hWhite, PMF.map_bind]
  congr 1
  funext b
  rw [PMF.map_comp]
  congr 1
  funext c i
  by_cases hi : i < N
  · have hc := bridgeBlockTotals_apply b c ⟨i, hi⟩
    have hcast (j : Fin i) : (j : ℕ) < N := j.isLt.trans hi
    change (extendIncrements b.val i, extendIncrements (bridgeBlockTotals b c).val i) = _
    apply Prod.ext
    · rw [hgrouped]
    · rw [show extendIncrements (bridgeBlockTotals b c).val i =
        (bridgeBlockTotals b c).val ⟨i, hi⟩ by simp [extendIncrements, hi], hc]
      rw [hgrouped]
      dsimp only
      simp only [whiteTotals, blockStart]
      have hb : extendIncrements b.val i = b.val ⟨i, hi⟩ := by
        simp [extendIncrements, hi]
      rw [hb]
      rw [show (∑ k : Fin i, b.val (Fin.castLE hi.le k)) =
          (∑ k ∈ Finset.range i, extendIncrements b.val k) by
        rw [← Fin.sum_univ_eq_sum_range (extendIncrements b.val) i]
        exact Finset.sum_congr rfl fun k _ => by
          simpa [extendIncrements, hcast k] using
            congrArg b.val (Fin.ext (Fin.val_castLE _ k))]
      exact Fin.sum_univ_eq_sum_range (fun j => extendIncrements c.val
        ((∑ k ∈ Finset.range i, extendIncrements b.val k) + j)) _
  · change (extendIncrements b.val i, extendIncrements (bridgeBlockTotals b c).val i) = _
    rw [hgrouped]
    simp [extendIncrements, hi]
end BGW.Multitype.TwoType.JointBridgeLimitPrefixAux
