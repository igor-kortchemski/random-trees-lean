/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionGH
import BGW.Looptrees.ExcursionCodingAux
import BGW.Looptrees.ParameterTwoAuxModulus
public import BGW.ContinuumTrees.Coding
public import BGW.Skorokhod.ContinuousEmbedding
import BGW.Skorokhod.Measurable
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Random evaluations of loop distances

A relatively compact sequence of continuous distances is determined by convergence at almost
every pair of times. The half coding distance has a uniform error bound in the coding path.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal Topology
open BGW.Skorokhod BGW.ContinuumTrees

namespace BGW.Looptrees.LooptreeBrownianLimit

local notation "Times" => unitInterval × unitInterval

/-- Half the tree coding formula on a càdlàg path. -/
@[expose] public noncomputable def halfExcursionCoding (f : D 1 ℝ) (p : Times) : ℝ :=
  (f p.1 + f p.2 - 2 * excursionInf f (min p.1 p.2) (max p.1 p.2)) / 2

set_option maxHeartbeats 650000 in
-- Joint evaluation and the two ordered time projections require large Borel instances.
/-- The two-time observation is jointly measurable. -/
public theorem measurable_halfExcursionCoding :
    Measurable (fun z : D 1 ℝ × Times => halfExcursionCoding z.1 z.2) := by
  let fstTime (z : D 1 ℝ × Times) := z.2.1
  let sndTime (z : D 1 ℝ × Times) := z.2.2
  have hfst : Measurable fstTime := measurable_fst.comp measurable_snd
  have hsnd : Measurable sndTime := measurable_snd.comp measurable_snd
  have h₁ : Measurable (fun z : D 1 ℝ × Times => z.1 (fstTime z)) :=
    (measurable_eval₂ (T := 1) (E := ℝ)).comp (measurable_fst.prodMk hfst)
  have h₂ : Measurable (fun z : D 1 ℝ × Times => z.1 (sndTime z)) :=
    (measurable_eval₂ (T := 1) (E := ℝ)).comp (measurable_fst.prodMk hsnd)
  have hInf : Measurable (fun z : D 1 ℝ × Times =>
      excursionInf z.1 (min (fstTime z) (sndTime z)) (max (fstTime z) (sndTime z))) :=
    measurable_excursionInf.comp
      (measurable_fst.prodMk ((hfst.min hsnd).prodMk (hfst.max hsnd)))
  unfold halfExcursionCoding
  exact ((h₁.add h₂).sub (hInf.const_mul 2)).div_const 2

/-- The two evaluations and the interval infimum each change by at most the path error. -/
public theorem dist_halfExcursionCoding_le (f : D 1 ℝ) (g : C(unitInterval, ℝ))
    {e : ℝ} (he : ∀ u, dist (f u) (g u) ≤ e) (p : Times) :
    dist (halfExcursionCoding f p) (Coding.codingDist g p.1 p.2 / 2) ≤ 2 * e := by
  have hfg (u : unitInterval) := abs_le.mp (Real.dist_eq (f u) (g u) ▸ he u)
  have hlo : Coding.intervalMin g p.1 p.2 - e ≤
      excursionInf f (min p.1 p.2) (max p.1 p.2) := by
    apply le_excursionInf_aux f min_le_max
    intro u hu
    linarith [(hfg u).1, Coding.intervalMin_le g p.1 p.2 (r := u) hu]
  obtain ⟨u, hu, hmin⟩ := Coding.exists_intervalMin g p.1 p.2
  have hb : BddBelow (f '' Icc (min p.1 p.2) (max p.1 p.2)) :=
    (BGW.Skorokhod.isBounded_range f).bddBelow.mono (image_subset_range _ _)
  have hhi : excursionInf f (min p.1 p.2) (max p.1 p.2) ≤
      Coding.intervalMin g p.1 p.2 + e := by
    rw [hmin]
    have h : excursionInf f (min p.1 p.2) (max p.1 p.2) ≤ f u :=
      csInf_le hb (mem_image_of_mem f hu)
    linarith [(hfg u).2]
  rw [Real.dist_eq, abs_le]
  unfold Coding.codingDist halfExcursionCoding
  constructor <;> linarith [(hfg p.1).1, (hfg p.1).2, (hfg p.2).1, (hfg p.2).2]

private theorem tendsto_uniform_of_dense_evals
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (d : ℕ → C(K, ℝ)) (g : C(K, ℝ)) (hc : IsCompact (closure (range d)))
    {S : Set K} (hS : Dense S) (h : ∀ t ∈ S, Tendsto (fun n => d n t) atTop (𝓝 (g t))) :
    Tendsto d atTop (𝓝 g) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨a, _, ms, hms, ht⟩ :=
    hc.tendsto_subseq (x := d ∘ ns) (fun n => subset_closure (mem_range_self (ns n)))
  have heq : a = g := by
    ext t
    have hclosed : IsClosed {t | a t = g t} := isClosed_eq a.continuous g.continuous
    apply closure_minimal (t := {t | a t = g t}) ?_ hclosed (hS t)
    intro u hu
    have ha := (((continuous_eval_const u : Continuous fun f : C(K, ℝ) => f u)).tendsto a).comp ht
    exact tendsto_nhds_unique ha ((h u hu).comp (hns.comp hms.tendsto_atTop))
  subst a
  exact ⟨ms, ht⟩

/-- Under almost-sure relative compactness, convergence in probability at independent sampled
times implies weak convergence of the continuous distance observations. -/
public theorem tendstoInDistribution_of_random_eval
    {Ω K : Type*} [MeasurableSpace Ω] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure K} [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    [MeasurableSpace C(K, ℝ)] [BorelSpace C(K, ℝ)]
    (d : ℕ → Ω → C(K, ℝ)) (g : Ω → C(K, ℝ))
    (hd : ∀ n, Measurable (d n)) (hg : Measurable g)
    (hc : ∀ᵐ ω ∂μ, IsCompact (closure (range fun n => d n ω)))
    (h : TendstoInMeasure (μ.prod ν) (fun n z => d n z.1 z.2) atTop (fun z => g z.1 z.2)) :
    TendstoInDistribution d atTop g (fun _ => μ) μ := by
  refine ⟨fun n => (hd n).aemeasurable, hg.aemeasurable, ?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, _, hms⟩ := (h.comp hns).exists_seq_tendsto_ae
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => d (ns (ms n)) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hc, Measure.ae_ae_of_ae_prod hms] with ω hcompact hω
    refine tendsto_uniform_of_dense_evals (fun n => d (ns (ms n)) ω) (g ω)
      (hcompact.of_isClosed_subset isClosed_closure (closure_mono ?_))
      (Measure.dense_of_ae hω) (fun _ hu => hu)
    rintro _ ⟨n, rfl⟩
    exact mem_range_self (ns (ms n))
  refine ⟨ms, (tendstoInDistribution_of_ae_tendsto
    (fun n => (hd (ns (ms n))).aemeasurable) hg.aemeasurable hconv).tendsto⟩

private theorem unitInterval_open_pos {U : Set unitInterval} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < (volume : Measure unitInterval) U := by
  rw [unitInterval.volume_apply]
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
  obtain ⟨t, ht⟩ := hne
  change (t : ℝ) ∈ V at ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t ht
  let a := max 0 ((t : ℝ) - ε / 2)
  let b := min 1 ((t : ℝ) + ε / 2)
  have hab : a < b := by
    dsimp only [a, b]
    apply max_lt <;> apply lt_min <;> linarith [t.property.1, t.property.2]
  have hsub : Set.Ioo a b ⊆ V ∩ (unitInterval : Set ℝ) := by
    intro r hr
    have ha := hr.1
    have hb := hr.2
    have hrb := hb.trans_le (min_le_right 1 ((t : ℝ) + ε / 2))
    have hra := (le_max_right 0 ((t : ℝ) - ε / 2)).trans_lt ha
    refine ⟨hball ?_, ⟨(le_max_left _ _).trans ha.le, hb.le.trans (min_le_left _ _)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hpos : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact hpos.trans_le (measure_mono hsub)

/-- Product Lebesgue measure on the time square has full support. -/
public theorem isOpenPosMeasure_volume_times : (volume : Measure Times).IsOpenPosMeasure := by
  let : (volume : Measure unitInterval).IsOpenPosMeasure :=
    ⟨fun _ hU hne => (unitInterval_open_pos hU hne).ne'⟩
  change ((volume : Measure unitInterval).prod volume).IsOpenPosMeasure
  infer_instance


/-- The random-pair estimate transfers to uniform weak convergence on a coupling with a
continuous limiting coding path. -/
public theorem tendstoInDistribution_of_loop_pair_error
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : ℕ → Ω → D 1 ℝ) (Y : Ω → C(unitInterval, ℝ))
    (d : D 1 ℝ → C(Times, ℝ)) (c : C(unitInterval, ℝ) → C(Times, ℝ))
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y) (hd : Measurable d) (hc : Measurable c)
    (hloop : ∀ᵐ ω ∂μ, ∀ n, IsLoopExcursion (X n ω))
    (hdloop : ∀ f, IsLoopExcursion f → ∀ p, d f p = excursionLoopDist f p.1 p.2)
    (hcode : ∀ g p, c g p = Coding.codingDist g p.1 p.2 / 2)
    (hclose : ∀ᵐ ω ∂μ, Tendsto
      (fun n => ⨆ u, dist (X n ω u) (Y ω u)) atTop (𝓝 0))
    (hpair : ∀ ε > 0, Tendsto (fun n =>
      ((Measure.map (X n) μ).prod (volume : Measure Times))
        {z | ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n => d ∘ X n) atTop (c ∘ Y) (fun _ => μ) μ := by
  let V : Measure Times := volume
  let : IsProbabilityMeasure V := inferInstanceAs (IsProbabilityMeasure (volume : Measure Times))
  let := isOpenPosMeasure_volume_times
  have hcomp : ∀ᵐ ω ∂μ, IsCompact (closure (range fun n => d (X n ω))) := by
    filter_upwards [hloop, hclose] with ω hω hlim
    refine isCompact_closure_range_loopDistances (fun n => X n ω) hω (Y ω)
      (fun n => ⨆ u, dist (X n ω u) (Y ω u)) hlim (fun n u => ?_)
      (fun n => d (X n ω)) fun n => hdloop (X n ω) (hω n)
    exact le_ciSup (bddAbove_range_dist (X n ω) (ofContinuous (T := 1) (Y ω))
      (OrderIso.refl _)) u
  let F (n : ℕ) (z : Ω × Times) := halfExcursionCoding (X n z.1) z.2
  let G (z : Ω × Times) := c (Y z.1) z.2
  have hae : ∀ᵐ z ∂μ.prod V, Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
    have h' : ∀ᵐ z ∂μ.prod V, Tendsto
        (fun n => ⨆ u, dist (X n z.1 u) (Y z.1 u)) atTop (𝓝 0) := by
      have hm : Measure.map Prod.fst (μ.prod V) = μ := by simp
      exact ae_of_ae_map (p := fun ω => Tendsto
        (fun n => ⨆ u, dist (X n ω u) (Y ω u)) atTop (𝓝 0))
        measurable_fst.aemeasurable (hm.symm ▸ hclose)
    filter_upwards [h'] with z hz
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => 2 * ⨆ u, dist (X n z.1 u) (Y z.1 u))
      (fun _ => dist_nonneg) (fun n => ?_) ?_
    · rw [show G z = Coding.codingDist (Y z.1) z.2.1 z.2.2 / 2 from hcode _ _]
      exact dist_halfExcursionCoding_le (X n z.1) (Y z.1)
        (le_ciSup (bddAbove_range_dist (X n z.1) (ofContinuous (T := 1) (Y z.1))
          (OrderIso.refl _))) z.2
    simpa using hz.const_mul (2 : ℝ)
  have hFm (n : ℕ) : Measurable (F n) :=
    measurable_halfExcursionCoding.comp (((hX n).comp measurable_fst).prodMk measurable_snd)
  have hFG := tendstoInMeasure_of_tendsto_ae (fun n => (hFm n).aestronglyMeasurable) hae
  apply tendstoInDistribution_of_random_eval (ν := V)
    (fun n => d ∘ X n) (c ∘ Y) (fun n => hd.comp (hX n)) (hc.comp hY) hcomp
  have hdf (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => (μ.prod V) {z | ε ≤ dist (d (X n z.1) z.2) (F n z)})
        atTop (𝓝 0) := by
    have heq (n : ℕ) :
        (μ.prod V) {z | ε ≤ dist (d (X n z.1) z.2) (F n z)} =
        ((Measure.map (X n) μ).prod V)
          {z | ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2|} := by
      have hm : Measurable (fun z : D 1 ℝ × Times => d z.1 z.2) :=
        continuous_eval.measurable.comp ((hd.comp measurable_fst).prodMk measurable_snd)
      have hmap : (Measure.map (X n) μ).prod V =
          Measure.map (Prod.map (X n) id) (μ.prod V) := by
        rw [← Measure.map_prod_map μ V (hX n) measurable_id, Measure.map_id]
      have hE : MeasurableSet {z : D 1 ℝ × Times |
          ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2|} := by
        apply measurableSet_le measurable_const
        exact continuous_abs.measurable.comp (hm.sub measurable_halfExcursionCoding)
      rw [hmap, Measure.map_apply ((hX n).prodMap measurable_id) hE]
      rfl
    exact (hpair ε hε).congr' (Eventually.of_forall fun n => (heq n).symm)
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  have hf := hdf (ε / 2) (half_pos hε)
  have hg := tendstoInMeasure_iff_dist.mp hFG (ε / 2) (half_pos hε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hf.add hg)
    (fun _ => by exact zero_le) (fun n => ?_)
  apply le_trans (measure_mono (t := {z | ε / 2 ≤ dist (d (X n z.1) z.2) (F n z)} ∪
    {z | ε / 2 ≤ dist (F n z) (G z)}) ?_) (measure_union_le _ _)
  intro z hz
  by_contra hn
  have h₁ : dist (d (X n z.1) z.2) (F n z) < ε / 2 :=
    lt_of_not_ge (fun h => hn (Or.inl h))
  have h₂ : dist (F n z) (G z) < ε / 2 :=
    lt_of_not_ge (fun h => hn (Or.inr h))
  change ε ≤ dist (d (X n z.1) z.2) (G z) at hz
  exact hz.not_gt ((dist_triangle _ (F n z) _).trans_lt (by linarith))

end BGW.Looptrees.LooptreeBrownianLimit
