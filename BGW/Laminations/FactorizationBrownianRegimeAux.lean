/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductions
public import BGW.Multitype.TwoType.BorelZeroDensity
import BGW.Laminations.FactorizationBrownianRegimeComparison
import BGW.Laminations.FactorizationBrownianRegimeAuxPathLaw
import BGW.Probability.SkorokhodLift

/-!
# [FerayKortchemski2018] Brownian regime: random assembly along a convergent density

Implementation support for `thm:cvlam`(ii) of [FerayKortchemski2018]. Along sizes `m j → ∞` and
prefix lengths `k j` with `k j / sqrt (m j) → ∞` and `k j / m j → γ ∈ [0, 1)`, the dotted prefix
partitions of a uniform minimal factorization converge in law to the Brownian triangulation.

The proof tags factorizations by size in the countable type `Σ n, MinimalFactorization _`,
transfers the prefix/tree law to the shifted-root law by the comparison
theorem, combines D1 with the two D2 errors by Slutsky's theorem at positive density, and lifts
the observation (the residual path and the two errors) by `exists_tendsto_ae_observed_lift`.
The reindexed deterministic criterion is then applied samplewise, with the clock change
`K + 1 → K`, and almost-sure convergence gives convergence in law.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open BGW BGW.Skorokhod
open BGW.Combinatorics.NonCrossingPartition
open scoped ENNReal NNReal Topology BGW.Laminations

namespace BGW.Laminations.LongCycleFactorization.AuxRegime

open BGW.Laminations BGW.Combinatorics.NonCrossing
open BGW.Multitype.TwoType

noncomputable section

/-! ### Finite inputs -/

/-- A proper nonempty prefix of a minimal factorization of the long cycle has `n - K` blocks.
Derived from the exact prefix law: every factorization has positive uniform mass. -/
private theorem blockCount_prefixPartition {n K : ℕ} (hK : 1 ≤ K) (hKn : K < n)
    (F : MinimalFactorization (finRotate n)) :
    blockCount (prefixPartition n K F) = n - K := by
  classical
  have hne : Nonempty (MinimalFactorization (finRotate n)) := ⟨F⟩
  have hmem : prefixPartition n K F ∈ (prefixPartitionLaw n K hne).support := by
    rw [prefixPartitionLaw_eq_map, PMF.mem_support_map_iff]
    refine ⟨F, ?_, rfl⟩
    rw [PMF.mem_support_iff, uniformFactorizationPMF_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (ENNReal.natCast_ne_top n))
  rw [PMF.mem_support_iff, prefixPartitionLaw_apply hK hKn] at hmem
  split_ifs at hmem with h
  · exact h
  · exact absurd rfl hmem

/-- Clock change `K + 1 → K` at a fixed tree:
`error_K ≤ (1 + 1/K) · error_(K+1) + 1/K`. -/
private theorem whiteChildPrefixClockError_le_succ (t : PlaneTree) {K : ℕ} (hK : 1 ≤ K) :
    whiteChildPrefixClockError t K ≤
      (1 + 1 / (K : ℝ)) * whiteChildPrefixClockError t (K + 1) + 1 / (K : ℝ) := by
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hbdd : BddAbove (Set.range fun s =>
      |whiteChildPrefixClock t (K + 1) s - (s : ℝ)|) := by
    obtain ⟨C, hC⟩ := (isBounded_range (whiteChildPrefixClock t (K + 1))).exists_norm_le
    refine ⟨C + 1, ?_⟩
    rintro _ ⟨s, rfl⟩
    have h1 := hC _ ⟨s, rfl⟩
    rw [Real.norm_eq_abs] at h1
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    exact abs_le.mpr ⟨by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
  unfold whiteChildPrefixClockError
  apply ciSup_le
  intro s
  have hs := le_ciSup hbdd s
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ A : ℕ, whiteChildPrefixClock t A s = S / A := ⟨_, fun A => rfl⟩
  rw [hS (K + 1)] at hs
  rw [hS K]
  have heq : S / (K : ℝ) - s =
      (1 + 1 / (K : ℝ)) * (S / ((K + 1 : ℕ) : ℝ) - s) + s / K := by
    push_cast
    field_simp
    ring
  rw [heq]
  calc |(1 + 1 / (K : ℝ)) * (S / ((K + 1 : ℕ) : ℝ) - s) + s / K|
      ≤ |(1 + 1 / (K : ℝ)) * (S / ((K + 1 : ℕ) : ℝ) - s)| + |(s : ℝ) / K| := abs_add_le _ _
    _ = (1 + 1 / (K : ℝ)) * |S / ((K + 1 : ℕ) : ℝ) - s| + (s : ℝ) / K := by
      rw [abs_mul, abs_of_pos (by positivity), abs_of_nonneg (div_nonneg s.2.1 hKR.le)]
    _ ≤ _ := by
      gcongr
      exact s.2.2

/-- The count-cell and tree forms of the maximal black right-corner count agree. -/
private theorem countCellBlackRightCornerMax_eq {N A : ℕ} (s : CountCell .even N A) :
    countCellBlackRightCornerMax s = treeBlackRightCornerMax s.1.tree := by
  unfold countCellBlackRightCornerMax treeBlackRightCornerMax countCellBlackCorner
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := blackCornerAt s.1.tree)
      (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i : Fin N =>
      blackCornerAt s.1.tree (Fin.cast (length_evenDepthAddresses s).symm i))
      (Finset.mem_univ (Fin.cast (length_evenDepthAddresses s) i))
    simpa using h

/-- Distinct interior local minima imply the source's closed-window condition (C1). This is the
same argument as the corresponding bridge in `FactorizationBrownianReductions`. -/
private theorem distinctIntervalMinima_ofContinuous (f : C(unitInterval, ℝ))
    (hf : DistinctLocalMinima f) : DistinctIntervalMinima (ofContinuous (T := 1) f) := by
  intro s t hst r₁ r₂ hr₁ hv₁ hr₂ hv₂
  let S : Set unitInterval := {u | (u : ℝ) ∈ Set.Icc (s : ℝ) (t : ℝ)}
  have hne : S.Nonempty := ⟨s, le_rfl, hst.le⟩
  have hcomp : IsCompact S := (isClosed_Icc.preimage continuous_subtype_val).isCompact
  obtain ⟨r, hrS, hinf, hmin⟩ :=
    hcomp.exists_sInf_image_eq_and_le hne f.continuous.continuousOn
  have hlocal (q : unitInterval) (hq : q ∈ Set.Ioo s t)
      (hqval : (ofContinuous (T := 1) f) q = cadlagWindowInf (ofContinuous f) s t) :
      IsLocalMin f q := by
    have hqr : f q = f r := hqval.trans hinf
    have hSnhds : S ∈ 𝓝 q := by
      have hopen : IsOpen {u : unitInterval | (u : ℝ) ∈ Set.Ioo (s : ℝ) (t : ℝ)} :=
        isOpen_Ioo.preimage continuous_subtype_val
      apply Filter.mem_of_superset (hopen.mem_nhds hq)
      intro u hu
      exact ⟨hu.1.le, hu.2.le⟩
    apply IsMinOn.isLocalMin (s := S) _ hSnhds
    intro u hu
    rw [hqr]
    exact hmin u hu
  apply hf (show r₁ ∈ Set.Ioo 0 1 from
      ⟨s.2.1.trans_lt hr₁.1, hr₁.2.trans_le t.2.2⟩)
    (show r₂ ∈ Set.Ioo 0 1 from ⟨s.2.1.trans_lt hr₂.1, hr₂.2.trans_le t.2.2⟩)
    (hlocal r₁ hr₁ hv₁) (hlocal r₂ hr₂ hv₂)
  exact hv₁.trans hv₂.symm

/-! ### The Brownian limit -/

private theorem intervalMin_sub_const (f : C(unitInterval, ℝ)) (c : ℝ) (s t : unitInterval) :
    BGW.ContinuumTrees.Coding.intervalMin (f - ContinuousMap.const unitInterval c) s t =
      BGW.ContinuumTrees.Coding.intervalMin f s t - c := by
  apply le_antisymm
  · obtain ⟨r, hr, hmin⟩ := BGW.ContinuumTrees.Coding.exists_intervalMin f s t
    calc
      BGW.ContinuumTrees.Coding.intervalMin (f - ContinuousMap.const unitInterval c) s t ≤
          (f - ContinuousMap.const unitInterval c) r :=
        BGW.ContinuumTrees.Coding.intervalMin_le _ s t hr
      _ = BGW.ContinuumTrees.Coding.intervalMin f s t - c := by
        simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, hmin]
  · obtain ⟨r, hr, hmin⟩ :=
      BGW.ContinuumTrees.Coding.exists_intervalMin (f - ContinuousMap.const unitInterval c) s t
    rw [hmin]
    have h := BGW.ContinuumTrees.Coding.intervalMin_le f s t hr
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    linarith

/-- Subtracting a constant does not change the coded compact. -/
private theorem continuousCompacts_sub_const (f : C(unitInterval, ℝ)) (c : ℝ) :
    continuousCompacts (f - ContinuousMap.const unitInterval c) = continuousCompacts f := by
  unfold continuousCompacts
  congr 1
  ext p
  simp only [continuousChordRelation, Set.mem_ofPred_eq, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, intervalMin_sub_const]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

/-- Almost every constructed Brownian triangulation is coded by a coding excursion. The witness
of `ae_brownianTriangulationLaw_good` is shifted down by its endpoint value. -/
theorem ae_isCodingExcursion :
    ∀ᵐ L ∂(brownianTriangulationLaw : Measure (NonemptyCompacts ClosedDisk)),
      ∃ f, IsCodingExcursion f ∧ L = continuousCompacts f := by
  filter_upwards [ae_brownianTriangulationLaw_good] with L ⟨f, hreg, hloop, hmin, hL, _, _⟩
  have hloc {s : unitInterval} (h : IsLocalMin (f - ContinuousMap.const unitInterval (f 0)) s) :
      IsLocalMin f s :=
    Filter.Eventually.mono h fun x hx => by
      simpa only [ContinuousMap.sub_apply, ContinuousMap.const_apply, sub_le_sub_iff_right]
        using hx
  refine ⟨f - ContinuousMap.const unitInterval (f 0), ⟨?_, ?_, fun t => ?_, ?_⟩, ?_⟩
  · simp
  · simp [← hloop]
  · simpa using hmin t
  · intro s t hs ht hls hlt hst
    exact hreg.1 hs ht (hloc hls) (hloc hlt) (by simpa using hst)
  · rw [continuousCompacts_sub_const, hL]

/-- The constructed Vervaat bridge is almost surely a coding excursion. -/
private theorem ae_vervaatBridge_isCodingExcursion :
    ∀ᵐ f ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)),
      IsCodingExcursion f := by
  have hS : MeasurableSet {f : C(unitInterval, ℝ) | f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t} := by
    apply IsClosed.measurableSet
    refine (isClosed_eq (continuous_eval_const 0) continuous_const).inter
      ((isClosed_eq (continuous_eval_const 1) continuous_const).inter ?_)
    have hI : {f : C(unitInterval, ℝ) | ∀ t, 0 ≤ f t} = ⋂ t, {f | 0 ≤ f t} :=
      Set.ext fun f => (Set.mem_iInter (x := f)
        (s := fun t => {f : C(unitInterval, ℝ) | 0 ≤ f t})).symm
    have hC : IsClosed {f : C(unitInterval, ℝ) | ∀ t, 0 ≤ f t} := by
      rw [hI]
      exact isClosed_iInter fun t => isClosed_le continuous_const (continuous_eval_const t)
    exact hC
  have hpath : ∀ᵐ f ∂(BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)),
      f 0 = 0 ∧ f 1 = 0 ∧ ∀ t, 0 ≤ f t := by
    rw [BGW.ContinuumTrees.VervaatBridge.coe_law,
      ae_map_iff BGW.ContinuumTrees.VervaatBridge.measurable_path.aemeasurable hS]
    exact Eventually.of_forall fun ω => ⟨BGW.ContinuumTrees.VervaatBridge.path_zero ω,
      BGW.ContinuumTrees.VervaatBridge.path_one ω,
      BGW.ContinuumTrees.VervaatBridge.path_nonneg ω⟩
  filter_upwards [hpath, ae_regularLocalMinima_vervaatBridge] with f h₁ h₂
  exact ⟨h₁.1, h₁.2.1, h₁.2.2, h₂.1⟩

/-- Continuous paths are measurably embedded in the Skorokhod space. -/
private theorem measurableEmbedding_ofContinuous :
    MeasurableEmbedding (ofContinuous (T := 1) : C(unitInterval, ℝ) → D 1 ℝ) :=
  Continuous.measurableEmbedding lipschitzWith_one_ofContinuous.continuous fun f g h => by
    ext t
    exact DFunLike.congr_fun h t

/-- A measurable map on càdlàg paths that codes every continuous path by its lamination. -/
private theorem exists_measurable_coding : ∃ Φ : D 1 ℝ → NonemptyCompacts ClosedDisk,
    Measurable Φ ∧ ∀ f : C(unitInterval, ℝ), Φ (ofContinuous f) = continuousCompacts f := by
  obtain ⟨Φ, hΦ, hcomp⟩ := measurableEmbedding_ofContinuous.exists_measurable_extend
    measurable_continuousCompacts fun _ => ⟨continuousCompacts 0⟩
  exact ⟨Φ, hΦ, fun f => congrFun hcomp f⟩


/-! ### Lifting an observed factorization -/

/-- Lift of a convergent observation of a uniform factorization. If the laws of observations
`obs j` of a uniform minimal factorization of size `m j` converge, the limit is almost surely
`Good`, and the dotted `k j`-prefix partitions converge to `Φ y` along every sequence whose
observations converge to a good `y`, then the dotted laws converge to the image of the limit
by `Φ`. Factorizations are tagged by size in a countable disjoint union and lifted with
`exists_tendsto_ae_observed_lift`. -/
private theorem tendsto_dottedPrefixLaw_of_observation {S : Type} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S]
    (m k : ℕ → ℕ) (obs : ∀ j, MinimalFactorization (finRotate (m j)) → S)
    (ν : ℕ → ProbabilityMeasure S)
    (hν : ∀ j, (ν j : Measure S) = ((uniformFactorizationPMF (m j)).map (obs j)).toMeasure)
    (Q : ProbabilityMeasure S) (hQ : Tendsto ν atTop (𝓝 Q))
    (Good : S → Prop) (hGood : ∀ᵐ y ∂(Q : Measure S), Good y)
    (Φ : S → NonemptyCompacts ClosedDisk) (hΦ : Measurable Φ)
    (hdet : ∀ (F : ∀ j, MinimalFactorization (finRotate (m j))) (y : S), Good y →
      Tendsto (fun j => obs j (F j)) atTop (𝓝 y) →
      Tendsto (fun j => dottedCompacts (prefixPartition (m j) (k j) (F j))) atTop
        (𝓝 (Φ y))) :
    Tendsto (fun j => dottedPrefixLaw (m j) (k j)) atTop (𝓝 (Q.map Φ)) := by
  classical
  let C := Σ n : ℕ, MinimalFactorization (finRotate n)
  let _ : MeasurableSpace C := ⊤
  have _ : MeasurableSingletonClass C := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let F0 : ∀ j, MinimalFactorization (finRotate (m j)) := fun j =>
    (uniformFactorizationPMF (m j)).support_nonempty.some
  let pick : ∀ j, C → MinimalFactorization (finRotate (m j)) := fun j c =>
    if h : c.1 = m j then h ▸ c.2 else F0 j
  have hpick (j : ℕ) (F : MinimalFactorization (finRotate (m j))) :
      pick j ⟨m j, F⟩ = F := by
    simp [pick]
  let P : ℕ → ProbabilityMeasure C := fun j =>
    ⟨((uniformFactorizationPMF (m j)).map (Sigma.mk (m j))).toMeasure, inferInstance⟩
  have hmapP (j : ℕ) {β : Type} [MeasurableSpace β] (G : C → β) :
      Measure.map G (P j : Measure C) =
        ((uniformFactorizationPMF (m j)).map fun F => G ⟨m j, F⟩).toMeasure := by
    change Measure.map G ((uniformFactorizationPMF (m j)).map (Sigma.mk (m j))).toMeasure = _
    rw [PMF.toMeasure_map _ _ measurable_from_top, PMF.map_comp]
    rfl
  let g : ℕ → C → S := fun j c => obs j (pick j c)
  have hg : ∀ j, Measurable (g j) := fun j => measurable_from_top
  have hPg : (fun j => (P j).map (g j)) = ν := by
    funext j
    apply Subtype.ext
    change Measure.map (g j) (P j : Measure C) = (ν j : Measure S)
    rw [hmapP, hν]
    simp only [g, hpick]
  obtain ⟨K, X, Y, hK, hX, hY, hLaw, hYlaw, hae⟩ :=
    BGW.Probability.exists_tendsto_ae_observed_lift P g hg Q (by rw [hPg]; exact hQ)
  let Fd : ∀ j, C → NonemptyCompacts ClosedDisk := fun j c =>
    dottedCompacts (prefixPartition (m j) (k j) (pick j c))
  let Z : ℕ → unitInterval → NonemptyCompacts ClosedDisk := fun j => Fd j ∘ K j
  have hZ : ∀ j, Measurable (Z j) := fun j => (measurable_from_top).comp (hK j)
  have hgoodY : ∀ᵐ ω ∂(volume : Measure unitInterval), Good (Y ω) := by
    apply ae_of_ae_map hY.aemeasurable
    rw [hYlaw]
    exact hGood
  have hconv : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Tendsto (fun j => Z j ω) atTop (𝓝 ((Φ ∘ Y) ω)) := by
    filter_upwards [hae, hgoodY] with ω hω hgood
    obtain ⟨hrel, hlim⟩ := hω
    apply hdet (fun j => pick j (K j ω)) (Y ω) hgood
    simpa only [hrel, g] using hlim
  have hD := tendstoInDistribution_of_ae_tendsto (fun j => (hZ j).aemeasurable)
    (hΦ.comp hY).aemeasurable hconv
  have hKlaw (j : ℕ) : Measure.map (K j) (volume : Measure unitInterval) = (P j : Measure C) := by
    have h := congrArg (Measure.map Prod.fst) (hLaw j)
    rw [Measure.map_map measurable_fst ((hK j).prodMk (hX j)),
      Measure.map_map measurable_fst (measurable_from_top : Measurable fun c : C => (c, g j c))]
      at h
    exact h.trans (Measure.map_id)
  have e1 (j : ℕ) : dottedPrefixLaw (m j) (k j) =
      ⟨Measure.map (Z j) (volume : Measure unitInterval), inferInstance⟩ := by
    apply Subtype.ext
    change (((uniformFactorizationPMF (m j)).map (prefixPartition (m j) (k j))).map
      dottedCompacts).toMeasure = Measure.map (Fd j ∘ K j) volume
    rw [← Measure.map_map measurable_from_top (hK j), hKlaw j, hmapP j, PMF.map_comp]
    simp only [Fd, hpick]
    rfl
  have e2 : Q.map Φ = ⟨Measure.map (Φ ∘ Y) (volume : Measure unitInterval), inferInstance⟩ := by
    apply Subtype.ext
    change Measure.map Φ (Q : Measure S) = _
    rw [← hYlaw, Measure.map_map hΦ hY]
  rw [e2]
  simp only [e1]
  exact hD.tendsto

/-! ### Samplewise criterion -/

/-- The reindexed deterministic criterion for the dotted prefix partitions of a sequence of
factorizations, with the observed D2 clock error at denominator `k j + 1` converted to the
criterion's denominator `k j`. -/
private theorem tendsto_dottedCompacts_of_observation (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hk1 : ∀ j, 1 ≤ k j) (hkm : ∀ j, k j < m j) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun j => (k j : ℝ) / Real.sqrt (m j)) atTop atTop)
    (hlin : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 γ))
    (B : ℕ → ℝ) (hB : Tendsto B atTop atTop)
    (F : ∀ j, MinimalFactorization (finRotate (m j))) (f : C(unitInterval, ℝ))
    (hf : IsCodingExcursion f)
    (h1 : Tendsto (fun j => blackResidualPath
      (blackCornerDualTreeEquiv (m j) (prefixPartition (m j) (k j) (F j))).1 (B j)) atTop
      (𝓝 (ofContinuous (T := 1) f)))
    (h2 : 0 < γ →
      Tendsto (fun j => whiteChildPrefixClockError
        (blackCornerDualTreeEquiv (m j) (prefixPartition (m j) (k j) (F j))).1 (k j + 1)) atTop
        (𝓝 0) ∧
      Tendsto (fun j => (treeBlackRightCornerMax
        (blackCornerDualTreeEquiv (m j) (prefixPartition (m j) (k j) (F j))).1 : ℝ) / (m j : ℝ))
        atTop (𝓝 0)) :
    Tendsto (fun j => dottedCompacts (prefixPartition (m j) (k j) (F j))) atTop
      (𝓝 (continuousCompacts f)) := by
  refine tendsto_dottedCompacts_of_D0_D1_D2_of_C1_reindexed m hm k
    (fun j => prefixPartition (m j) (k j) (F j))
    (fun j => blockCount_prefixPartition (hk1 j) (hkm j) (F j)) hγ0 hγ1 hsqrt hlin f hf.1
    hf.2.1 (distinctIntervalMinima_ofContinuous f hf.2.2.2) B hB h1 fun hγ => ⟨?_, (h2 hγ).2⟩
  have hk : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) hsqrt
    have hm1 : (1 : ℝ) ≤ Real.sqrt (m j) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast (hk1 j).trans (hkm j).le
    exact div_le_self (Nat.cast_nonneg _) hm1
  have hinv : Tendsto (fun j => 1 / (k j : ℝ)) atTop (𝓝 0) := by
    exact tendsto_const_nhds.div_atTop hk
  have hbound := (((tendsto_const_nhds (x := (1 : ℝ))).add hinv).mul (h2 hγ).1).add hinv
  simp only [add_zero, mul_zero] at hbound
  refine squeeze_zero (fun j => Real.iSup_nonneg fun _ => abs_nonneg _) (fun j => ?_) hbound
  exact whiteChildPrefixClockError_le_succ _ (hk1 j)


/-! ### Random assembly along a convergent density -/

private theorem toReal_toOuterMeasure_le_add {α : Type*} (p : PMF α) {s a b : Set α}
    (h : s ⊆ a ∪ b) :
    (p.toOuterMeasure s).toReal ≤ (p.toOuterMeasure a).toReal + (p.toOuterMeasure b).toReal := by
  have huniv : p.toOuterMeasure Set.univ = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff (p := p) (s := Set.univ)).mpr (Set.subset_univ _)
  have hne (u : Set α) : p.toOuterMeasure u ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ u)).trans huniv.le)
  rw [← ENNReal.toReal_add (hne a) (hne b)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne a, hne b⟩)
    ((measure_mono h).trans (measure_union_le a b))

/-- Random assembly along a convergent density, from the shifted-root inputs. Along sizes
`m j → ∞` and prefix lengths `1 ≤ k j < m j` with `k j / sqrt (m j) → ∞` and
`k j / m j → γ ∈ [0, 1)`, D1 for the shifted residual path at a scale `B j → ∞` and, at positive
density, both D2 errors in probability give convergence in law of the dotted prefix
partitions to the Brownian triangulation. The observation is the residual path and, at positive
density, the two errors; at zero density the error coordinates are identically zero. -/
private theorem tendsto_dottedPrefixLaw_of_shiftedLaws (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hk1 : ∀ j, 1 ≤ k j) (hkm : ∀ j, k j < m j) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun j => (k j : ℝ) / Real.sqrt (m j)) atTop atTop)
    (hlin : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 γ))
    (B : ℕ → ℝ) (hB : Tendsto B atTop atTop)
    (hD1 : Tendsto (fun j => BGW.Multitype.TwoType.LongCycleFactorization.shiftedResidualPathLaw (m j) (k j)
      (hkm j) (B j)) atTop (𝓝 brownianExcursionLaw))
    (hD2 : 0 < γ → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => ((BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw (m j) (k j)
        (hkm j)).toOuterMeasure
          {s | ε ≤ whiteChildPrefixClockError s.1.tree (k j + 1)}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun j => ((BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw (m j) (k j)
        (hkm j)).toOuterMeasure
          {s | ε ≤ (countCellBlackRightCornerMax s : ℝ) / (m j : ℝ)}).toReal) atTop (𝓝 0)) :
    Tendsto (fun j => dottedPrefixLaw (m j) (k j)) atTop (𝓝 brownianTriangulationLaw) := by
  classical
  let E : ℕ → PlaneTree → ℝ × ℝ := fun j t =>
    if 0 < γ then
      (whiteChildPrefixClockError t (k j + 1), (treeBlackRightCornerMax t : ℝ) / m j)
    else (0, 0)
  let obsT : ℕ → PlaneTree → D 1 ℝ × (ℝ × ℝ) := fun j t => (blackResidualPath t (B j), E j t)
  let obs : ∀ j, MinimalFactorization (finRotate (m j)) → D 1 ℝ × (ℝ × ℝ) := fun j F =>
    obsT j (blackCornerDualTreeEquiv (m j) (prefixPartition (m j) (k j) F)).1
  let law : ∀ j, PMF (CountCell .even (m j - k j) (k j + 1)) := fun j =>
    BGW.Multitype.TwoType.LongCycleFactorization.shiftedRootCountLaw (m j) (k j) (hkm j)
  have hlaw (j : ℕ) : (uniformFactorizationPMF (m j)).map (obs j) =
      (law j).map fun s => obsT j s.1.tree := by
    have hne : Nonempty (MinimalFactorization (finRotate (m j))) :=
      ⟨(uniformFactorizationPMF (m j)).support_nonempty.some⟩
    have hcmp := prefixPartitionLaw_map_dualTree_eq_shiftedRootCountLaw (hk1 j) (hkm j) hne
    calc (uniformFactorizationPMF (m j)).map (obs j)
        = (prefixPartitionLaw (m j) (k j) hne).map
            (fun P => obsT j (blackCornerDualTreeEquiv (m j) P).1) := by
          rw [prefixPartitionLaw_eq_map, PMF.map_comp]
          rfl
      _ = ((prefixPartitionLaw (m j) (k j) hne).map
            (fun P => (⟨(blackCornerDualTreeEquiv (m j) P).1, .even⟩ : TwoTypeTree))).map
            (fun tt => obsT j tt.tree) := by
          rw [PMF.map_comp]
          rfl
      _ = _ := by
          rw [hcmp, PMF.map_comp]
          rfl
  let μ : ℕ → ProbabilityMeasure (D 1 ℝ × (ℝ × ℝ)) := fun j =>
    ⟨((law j).map fun s => obsT j s.1.tree).toMeasure, inferInstance⟩
  have hfst (j : ℕ) : (μ j).map Prod.fst =
      BGW.Multitype.TwoType.LongCycleFactorization.shiftedResidualPathLaw (m j) (k j) (hkm j) (B j) := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map Prod.fst (PMF.toMeasure _) = _
    rw [PMF.toMeasure_map _ _ measurable_fst, PMF.map_comp,
      AuxPathLaw.coe_shiftedResidualPathLaw]
    rfl
  have herr : ∀ ε > 0, Tendsto (fun j => (μ j : Measure (D 1 ℝ × (ℝ × ℝ))).real
      {ω | ε < dist ω.2 ((0 : ℝ), (0 : ℝ))}) atTop (𝓝 0) := by
    intro ε hε
    have hreal (j : ℕ) : (μ j : Measure (D 1 ℝ × (ℝ × ℝ))).real
        {ω | ε < dist ω.2 ((0 : ℝ), (0 : ℝ))} =
        ((law j).toOuterMeasure {s | ε < dist (E j s.1.tree) ((0 : ℝ), (0 : ℝ))}).toReal := by
      rw [measureReal_def]
      change ((PMF.map _ _).toMeasure _).toReal = _
      rw [PMF.toMeasure_apply_eq_toOuterMeasure, PMF.toOuterMeasure_map_apply]
      rfl
    simp only [hreal]
    by_cases hγ : 0 < γ
    · obtain ⟨h1, h2⟩ := hD2 hγ ε hε
      refine squeeze_zero (fun j => ENNReal.toReal_nonneg) (fun j => ?_)
        (by simpa only [add_zero] using h1.add h2)
      apply toReal_toOuterMeasure_le_add
      intro s hs
      have hs0 : ε < dist (E j s.1.tree) ((0 : ℝ), (0 : ℝ)) := hs
      have hw : 0 ≤ whiteChildPrefixClockError s.1.tree (k j + 1) :=
        Real.iSup_nonneg fun _ => abs_nonneg _
      have hc : 0 ≤ (treeBlackRightCornerMax s.1.tree : ℝ) / m j := by positivity
      have hEj : E j s.1.tree = (whiteChildPrefixClockError s.1.tree (k j + 1),
          (treeBlackRightCornerMax s.1.tree : ℝ) / m j) := by
        simp only [E, hγ, ↓reduceIte]
      rw [hEj, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_nonneg hw,
        abs_of_nonneg hc] at hs0
      rcases lt_max_iff.mp hs0 with h | h
      · exact Or.inl h.le
      · right
        change ε ≤ (countCellBlackRightCornerMax s : ℝ) / m j
        rw [countCellBlackRightCornerMax_eq]
        exact h.le
    · have hE (j : ℕ) (t : PlaneTree) : E j t = ((0 : ℝ), (0 : ℝ)) := by
        simp only [E, hγ, ↓reduceIte]
      have hzero (j : ℕ) : ((law j).toOuterMeasure
          {s | ε < dist (E j s.1.tree) ((0 : ℝ), (0 : ℝ))}).toReal = 0 := by
        have hsub : {s : CountCell .even (m j - k j) (k j + 1) |
            ε < dist (E j s.1.tree) ((0 : ℝ), (0 : ℝ))} ⊆ ∅ := by
          intro s hs
          have h : ε < dist (E j s.1.tree) ((0 : ℝ), (0 : ℝ)) := hs
          rw [hE, dist_self] at h
          exact absurd h (not_lt.mpr hε.le)
        rw [measure_mono_null hsub measure_empty, ENNReal.toReal_zero]
      simp only [hzero]
      exact tendsto_const_nhds
  have hS := BGW.Probability.tendsto_map_prodMk_of_tendsto_of_error
    (Ω := fun _ => D 1 ℝ × (ℝ × ℝ)) μ (X := fun _ => Prod.fst) (Y := fun _ => Prod.snd)
    (fun _ => measurable_fst) (fun _ => measurable_snd) (P := brownianExcursionLaw)
    (c := ((0 : ℝ), (0 : ℝ))) (by simp only [hfst]; exact hD1) herr
  have hQ : Tendsto μ atTop
      (𝓝 (brownianExcursionLaw.map fun x => (x, ((0 : ℝ), (0 : ℝ))))) := by
    refine hS.congr fun j => ?_
    apply Subtype.ext
    exact Measure.map_id
  have hGood : ∀ᵐ y ∂((brownianExcursionLaw.map fun x => (x, ((0 : ℝ), (0 : ℝ)))) :
      Measure (D 1 ℝ × (ℝ × ℝ))),
      ∃ f, IsCodingExcursion f ∧ y = (ofContinuous (T := 1) f, ((0 : ℝ), (0 : ℝ))) := by
    have hemb : MeasurableEmbedding
        (fun f : C(unitInterval, ℝ) => (ofContinuous (T := 1) f, ((0 : ℝ), (0 : ℝ)))) :=
      Continuous.measurableEmbedding
        (lipschitzWith_one_ofContinuous.continuous.prodMk continuous_const)
        fun f g h => measurableEmbedding_ofContinuous.injective (congrArg Prod.fst h)
    have hmeas : ((brownianExcursionLaw.map fun x => (x, ((0 : ℝ), (0 : ℝ)))) :
        Measure (D 1 ℝ × (ℝ × ℝ))) =
        Measure.map (fun f : C(unitInterval, ℝ) => (ofContinuous (T := 1) f, ((0 : ℝ), (0 : ℝ))))
          (BGW.ContinuumTrees.VervaatBridge.law : Measure C(unitInterval, ℝ)) := by
      change Measure.map _ (Measure.map ofContinuous _) = _
      rw [Measure.map_map measurable_prodMk_right measurable_ofContinuous]
      rfl
    rw [hmeas, hemb.ae_map_iff]
    filter_upwards [ae_vervaatBridge_isCodingExcursion] with f hf
    exact ⟨f, hf, rfl⟩
  obtain ⟨Φ₀, hΦ₀, hΦ₀c⟩ := exists_measurable_coding
  have hdet : ∀ (F : ∀ j, MinimalFactorization (finRotate (m j))) (y : D 1 ℝ × (ℝ × ℝ)),
      (∃ f, IsCodingExcursion f ∧ y = (ofContinuous (T := 1) f, ((0 : ℝ), (0 : ℝ)))) →
      Tendsto (fun j => obs j (F j)) atTop (𝓝 y) →
      Tendsto (fun j => dottedCompacts (prefixPartition (m j) (k j) (F j))) atTop
        (𝓝 (Φ₀ y.1)) := by
    rintro F _ ⟨f, hf, rfl⟩ hconv
    rw [hΦ₀c]
    apply tendsto_dottedCompacts_of_observation m k hm hk1 hkm hγ0 hγ1 hsqrt hlin B hB F f hf
    · exact (continuous_fst.tendsto _).comp hconv
    · intro hγ
      have h2 : Tendsto (fun j => (obs j (F j)).2) atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
        (continuous_snd.tendsto _).comp hconv
      simp only [obs, obsT, E, hγ, ↓reduceIte] at h2
      exact ⟨(continuous_fst.tendsto _).comp h2, (continuous_snd.tendsto _).comp h2⟩
  have hmain := tendsto_dottedPrefixLaw_of_observation m k obs μ
    (fun j => by
      change ((law j).map fun s => obsT j s.1.tree).toMeasure = _
      rw [hlaw])
    _ hQ _ hGood (fun y => Φ₀ y.1) (hΦ₀.comp measurable_fst) hdet
  have hlim : (brownianExcursionLaw.map fun x => (x, ((0 : ℝ), (0 : ℝ)))).map
      (fun y => Φ₀ y.1) = brownianTriangulationLaw := by
    apply Subtype.ext
    rw [brownianTriangulationLaw_eq_map]
    change Measure.map _ (Measure.map _ (Measure.map ofContinuous _)) =
      Measure.map continuousCompacts _
    rw [Measure.map_map measurable_prodMk_right measurable_ofContinuous,
      Measure.map_map (g := fun y : D 1 ℝ × (ℝ × ℝ) => Φ₀ y.1)
        (f := (fun x => (x, ((0 : ℝ), (0 : ℝ)))) ∘ ofContinuous (T := 1))
        (hΦ₀.comp measurable_fst) (measurable_prodMk_right.comp measurable_ofContinuous)]
    congr 1
    funext f
    exact hΦ₀c f
  rw [← hlim]
  exact hmain

/-- Random assembly along a convergent density `γ ∈ [0, 1)`: D1 and D2 at positive
density, and D1 at zero density. -/
theorem tendsto_dottedPrefixLaw_of_ratio (m k : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (hk1 : ∀ j, 1 ≤ k j) (hkm : ∀ j, k j < m j) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hsqrt : Tendsto (fun j => (k j : ℝ) / Real.sqrt (m j)) atTop atTop)
    (hlin : Tendsto (fun j => (k j : ℝ) / m j) atTop (𝓝 γ)) :
    Tendsto (fun j => dottedPrefixLaw (m j) (k j)) atTop (𝓝 brownianTriangulationLaw) := by
  rcases hγ0.lt_or_eq with hγ | hγ
  · exact tendsto_dottedPrefixLaw_of_shiftedLaws m k hm hk1 hkm hγ0 hγ1 hsqrt hlin _
      (BGW.Multitype.TwoType.LongCycleFactorization.tendsto_brownianScale m k hm hlin hγ hγ1)
      (BGW.Multitype.TwoType.LongCycleFactorization.tendsto_shiftedResidual_excursion m k hkm hm hlin hγ hγ1)
      fun _ _ hε =>
        BGW.Multitype.TwoType.LongCycleFactorization.tendsto_shiftedClock_and_corner m k hkm hm hlin hγ hγ1 hε
  · subst hγ
    exact tendsto_dottedPrefixLaw_of_shiftedLaws m k hm hk1 hkm le_rfl hγ1 hsqrt hlin _
      (BGW.Multitype.TwoType.LongCycleFactorization.tendsto_borelZeroDensity_scaleRatio m k hkm hm hsqrt hlin).2.2.2
      (BGW.Multitype.TwoType.LongCycleFactorization.tendsto_borelZeroDensityResidual_excursion m k hkm hm hsqrt hlin)
      fun h => absurd h (lt_irrefl 0)

end

end BGW.Laminations.LongCycleFactorization.AuxRegime
