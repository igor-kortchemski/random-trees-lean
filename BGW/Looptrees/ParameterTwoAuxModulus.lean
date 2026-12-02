/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionQuotient
import BGW.Looptrees.ExcursionCodingAux
import BGW.ContinuumTrees.Coding
import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness from uniform excursion couplings

The excursion bound supplies a modulus for a sequence of looptree distances whenever its
coding paths converge uniformly to a continuous function.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology UniformConvergence
open BGW.Skorokhod BGW.ContinuumTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

private theorem inf_close (f : D 1 ℝ) (g : C(unitInterval, ℝ)) (s t : unitInterval)
    {e : ℝ} (he : ∀ u, dist (f u) (g u) ≤ e) :
    Coding.intervalMin g s t - e ≤ excursionInf f (min s t) (max s t) := by
  apply le_excursionInf_aux f min_le_max
  intro u hu
  have hm := Coding.intervalMin_le g s t (r := u) hu
  have hb := (abs_le.mp (Real.dist_eq (f u) (g u) ▸ he u)).1
  linarith

private theorem loopDist_le_of_uniform (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (g : C(unitInterval, ℝ)) {e : ℝ} (he : ∀ u, dist (f u) (g u) ≤ e)
    (s t : unitInterval) :
    excursionLoopDist f s t ≤ Coding.codingDist g s t + 4 * e := by
  wlog hst : s ≤ t generalizing s t
  · rw [excursionLoopDist_comm f hf s t, Coding.codingDist_comm g s t]
    exact this t s (le_of_not_ge hst)
  rcases hst.eq_or_lt with rfl | hlt
  · rw [excursionLoopDist_self f hf, Coding.codingDist_self, zero_add]
    linarith [dist_nonneg (x := f s) (y := g s), he s]
  have hinf := inf_close f g s t he
  rw [min_eq_left hst, max_eq_right hst] at hinf
  have hl : dist (Function.leftLim f t) (g t) ≤ e := by
    rcases eq_or_neBot (𝓝[<] t) with ht | ht
    · rw [leftLim_eq_of_eq_bot _ ht]
      exact he t
    · let := ht
      exact isClosed_Iic.mem_of_tendsto
        (((isCadlag f).tendsto_nhdsLT_leftLim t).dist
          ((g.continuous.tendsto t).mono_left nhdsWithin_le_nhds))
        (Eventually.of_forall he)
  have hs := (abs_le.mp (Real.dist_eq (f s) (g s) ▸ he s)).2
  have ht := (abs_le.mp (Real.dist_eq (Function.leftLim f t) (g t) ▸ hl)).2
  unfold Coding.codingDist
  linarith [excursionLoopDist_le_control f hf s t hlt]

private theorem loopDist_oscillation (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (p r : unitInterval × unitInterval) :
    dist (excursionLoopDist f p.1 p.2) (excursionLoopDist f r.1 r.2) ≤
      excursionLoopDist f p.1 r.1 + excursionLoopDist f p.2 r.2 := by
  rw [Real.dist_eq, abs_le]
  have h₁ := excursionLoopDist_triangle f hf p.1 r.1 p.2
  have h₂ := excursionLoopDist_triangle f hf r.1 r.2 p.2
  have h₃ := excursionLoopDist_triangle f hf r.1 p.1 r.2
  have h₄ := excursionLoopDist_triangle f hf p.1 p.2 r.2
  rw [excursionLoopDist_comm f hf r.2 p.2] at h₂
  rw [excursionLoopDist_comm f hf r.1 p.1] at h₃
  constructor <;> linarith

/-- Distances coded by uniformly convergent loop excursions have relatively compact range. -/
public theorem isCompact_closure_range_loopDistances
    (f : ℕ → D 1 ℝ) (hf : ∀ n, IsLoopExcursion (f n))
    (g : C(unitInterval, ℝ)) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hclose : ∀ n u, dist (f n u) (g u) ≤ e n)
    (d : ℕ → C(unitInterval × unitInterval, ℝ))
    (hd : ∀ n p, d n p = excursionLoopDist (f n) p.1 p.2) :
    IsCompact (closure (range d)) := by
  have hmod (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ p r, dist p r < δ → ∀ n, dist (d n p) (d n r) < ε := by
    have hu := CompactSpace.uniformContinuous_of_continuous (Coding.continuous_codingDist g)
    obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp hu (ε / 4) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (he.eventually_lt_const (show 0 < ε / 16 by positivity))
    let early : Fin N → (unitInterval × unitInterval → ℝ) := fun n => d n
    have hEarly : UniformEquicontinuous early :=
      uniformEquicontinuous_finite.mpr fun n =>
        CompactSpace.uniformContinuous_of_continuous (d n).continuous
    obtain ⟨γ, hγ, hγd⟩ := Metric.uniformEquicontinuous_iff.mp hEarly ε hε
    refine ⟨min δ γ, lt_min hδ hγ, fun p r hpr n => ?_⟩
    by_cases hn : n < N
    · exact hγd p r (hpr.trans_le (min_le_right _ _)) ⟨n, hn⟩
    have hp₁ : dist p.1 r.1 < δ := (le_max_left _ _).trans_lt
      (hpr.trans_le (min_le_left _ _))
    have hp₂ : dist p.2 r.2 < δ := (le_max_right _ _).trans_lt
      (hpr.trans_le (min_le_left _ _))
    have h₁ := hδg (a := (p.1, r.1)) (b := (p.1, p.1))
      (by simpa [Prod.dist_eq, dist_comm r.1 p.1, hδ] using hp₁)
    have h₂ := hδg (a := (p.2, r.2)) (b := (p.2, p.2))
      (by simpa [Prod.dist_eq, dist_comm r.2 p.2, hδ] using hp₂)
    rw [Coding.codingDist_self, Real.dist_eq, sub_zero] at h₁ h₂
    rw [hd, hd]
    linarith [loopDist_oscillation (f n) (hf n) p r,
      loopDist_le_of_uniform (f n) (hf n) g (hclose n) p.1 r.1,
      loopDist_le_of_uniform (f n) (hf n) g (hclose n) p.2 r.2,
      le_abs_self (Coding.codingDist g p.1 r.1),
      le_abs_self (Coding.codingDist g p.2 r.2), hN n (Nat.le_of_not_gt hn)]
  have hF : UniformEquicontinuous (fun d' : range d => (d'.1 : _ → ℝ)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hd'⟩ := hmod ε hε
    refine ⟨δ, hδ, fun p r hpr d' => ?_⟩
    rcases d' with ⟨_, ⟨n, rfl⟩⟩
    exact hd' p r hpr n
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto e he).bddAbove
  let S := {K : Set (unitInterval × unitInterval) | IsCompact K}
  let : T2Space (UniformOnFun (unitInterval × unitInterval) ℝ S) :=
    UniformOnFun.t2Space_of_covering (by
      refine eq_univ_iff_forall.mpr (fun x => ?_)
      exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    (fun K _ => hF.equicontinuous.equicontinuousOn K) ?_
  intro _ _ p _
  refine ⟨Icc 0 (Coding.codingDist g p.1 p.2 + 4 * B), isCompact_Icc, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [hd]
  exact ⟨excursionLoopDist_nonneg (f n) (hf n) _ _,
    (loopDist_le_of_uniform (f n) (hf n) g (hclose n) _ _).trans
      (by linarith [hB (mem_range_self n)])⟩

/-- Almost-sure relative compactness of the coupled range implies tightness of its marginals. -/
public theorem isTightMeasureSet_map_of_ae_compact_range
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [Nonempty E]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (hc : ∀ᵐ ω ∂μ, IsCompact (closure (range fun n => X n ω))) :
    IsTightMeasureSet (range fun n => Measure.map (X n) μ) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let d := TopologicalSpace.denseSeq E
  let r (k : ℕ) : ℝ := 1 / (k + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  let C (k N : ℕ) := ⋃ j : Fin N, Metric.closedBall (d j) (r k)
  let A (k N : ℕ) := ⋂ n, X n ⁻¹' (C k N)
  have hC k N : IsClosed (C k N) :=
    isClosed_iUnion_of_finite fun _ => Metric.isClosed_closedBall
  have hA k N : MeasurableSet (A k N) :=
    MeasurableSet.iInter fun n => (hC k N).measurableSet.preimage (hX n)
  have hmono k : Monotone (A k) := by
    intro N M hNM ω hω
    refine mem_iInter.mpr fun n => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hω n)
    exact mem_iUnion.mpr ⟨⟨j, j.isLt.trans_le hNM⟩, hj⟩
  have hcover k : μ (⋂ N, (A k N)ᶜ) = 0 := by
    rw [← compl_iUnion]
    apply (ae_iff (μ := μ) (p := fun ω => ω ∈ ⋃ N, A k N)).mp
    filter_upwards [hc] with ω hω
    have hu : ∀ x : E, ∃ j, x ∈ Metric.ball (d j) (r k) := by
      intro x
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ :=
        Metric.mem_closure_iff.mp ((TopologicalSpace.denseRange_denseSeq E) x) _ (hr k)
      exact ⟨j, Metric.mem_ball.mpr (by simpa [dist_comm] using hj)⟩
    obtain ⟨J, _, hJ, hsub⟩ := hω.elim_finite_subcover_image
      (b := Set.univ) (c := fun j : ℕ => Metric.ball (d j) (r k))
      (fun _ _ => Metric.isOpen_ball) (fun x _ => by simpa using hu x)
    obtain ⟨N, hN⟩ := hJ.bddAbove
    refine mem_iUnion.mpr ⟨N + 1, mem_iInter.mpr (fun n => ?_)⟩
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hsub (subset_closure (mem_range_self n)))
    exact mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le (hN hj)⟩, Metric.ball_subset_closedBall hx⟩
  obtain ⟨b, hb, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  have hchoose k : ∃ N, μ ((A k N)ᶜ) < b k := by
    have ha : Antitone (fun N => (A k N)ᶜ) := fun _ _ h => compl_subset_compl.mpr (hmono k h)
    apply iInf_lt_iff.mp
    rw [← ha.measure_iInter (fun N => (hA k N).compl.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩, hcover]
    exact hb k
  choose N hN using hchoose
  let K := ⋂ k, C k (N k)
  have hK : IsClosed K := isClosed_iInter fun k => hC k (N k)
  refine ⟨K, TotallyBounded.isCompact_of_isClosed ?_ hK, ?_⟩
  · apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
    have hrk : r k < δ := by
      dsimp [r]
      apply (div_lt_iff₀ (by positivity)).2
      have hlt := (div_lt_iff₀ hδ).mp hk
      linarith
    refine ⟨range (fun j : Fin (N k) => d j), finite_range _, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hx k)
    exact mem_iUnion₂.mpr ⟨_, mem_range_self j, Metric.mem_ball.mpr (hj.trans_lt hrk)⟩
  · rintro _ ⟨n, rfl⟩
    rw [Measure.map_apply (hX n) hK.measurableSet.compl]
    refine (measure_mono (t := ⋃ k, (A k (N k))ᶜ) ?_).trans
      ((measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun k => (hN k).le).trans hsum.le))
    intro ω hω
    by_contra hh
    apply hω
    refine mem_iInter.mpr fun k => mem_iInter.mp (show ω ∈ A k (N k) from ?_) n
    by_contra hk
    exact hh (mem_iUnion.mpr ⟨k, hk⟩)

end BGW.Looptrees.LooptreeBrownianLimit
