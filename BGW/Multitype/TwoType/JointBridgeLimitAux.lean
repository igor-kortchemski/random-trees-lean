/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.BridgeConvergence.TiltedA2
public import BGW.Multitype.TwoType.TwoCoordinateBridge
import all BGW.Multitype.TwoType.TwoCoordinateBridge
import all BGW.Probability.WeightedBridge.Basic
public import BGW.ContinuumTrees.BrownianD
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import BGW.Skorokhod.MeasurableLaws
public import BGW.Skorokhod.Postcomp
import BGW.Skorokhod.ProductPaths
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import BGW.Skorokhod.PolishTightness

/-! # Finite block observations of iid rows -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Multitype.TwoType.JointBridgeLimitAux

open BGW.Probability.BridgeConvergence BGW.Skorokhod
open BGW.Probability.WeightedBridge (normalizer sumEvent iidStepMeasure
  iidStepMeasure_sumEvent stepTotalMass normalizedStepLaw)

/-- The prefix of an infinite sequence with its coordinates indexed by a finite interval. -/
def prefixVector {X : Type*} (m : ℕ) (x : ℕ → X) : Fin m → X := fun i => x i

/-- Prefix projection is measurable in the product sigma-algebra. -/
theorem measurable_prefix {X : Type*} [MeasurableSpace X] (m : ℕ) :
    Measurable (prefixVector (X := X) m) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

/-- The prefix of an iid sequence has the corresponding finite product law. -/
theorem map_prefix {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (m : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => P)).map (prefixVector m) =
      Measure.pi (fun _ : Fin m => P) := by
  change (Measure.infinitePi (fun _ : ℕ => P)).map
    (fun (x : ℕ → X) (i : Fin m) => x (i : ℕ)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin m => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

/-- For PMF weights the endpoint event of a finite iid row has mass equal to its normalizer. -/
theorem iid_sumEvent (ν : PMF ℕ) (k j : ℕ) :
    (Measure.pi (fun _ : Fin k => ν.toMeasure)) (sumEvent k j) =
      (normalizer (stepWeights ν) k j : ℝ≥0∞) := by
  have hcoe (i : ℕ) : (stepWeights ν i : ℝ≥0∞) = ν i :=
    ENNReal.coe_toNNReal (ν.apply_ne_top i)
  have hmass : stepTotalMass (stepWeights ν) = 1 := by
    simp only [stepTotalMass, hcoe, ν.tsum_coe]
  have h0 : stepTotalMass (stepWeights ν) ≠ 0 := by simp [hmass]
  have ht : stepTotalMass (stepWeights ν) ≠ ∞ := by simp [hmass]
  have hν : normalizedStepLaw (stepWeights ν) h0 ht = ν := by
    ext i
    simp [hcoe, hmass]
  simpa [iidStepMeasure, hν, hmass] using
    iidStepMeasure_sumEvent (stepWeights ν) h0 ht k j

/-- The sum of the coordinates preceding `i`, counted in the natural-number indexing. -/
def blockStart {m : ℕ} (b : Fin m → ℕ) (i : Fin m) : ℕ :=
  ∑ k : Fin i, b (Fin.castLE i.isLt.le k)

/-- The white sums formed by the consecutive blocks of lengths `b`. -/
def whiteTotals {m : ℕ} (b : Fin m → ℕ) (x : ℕ → ℕ) : Fin m → ℕ :=
  fun i => ∑ j : Fin (b i), x (blockStart b i + j)

/-- The coordinates in the white blocks are independent because the block index is injective. -/
theorem whiteTotals_atom (ν : PMF ℕ) {m : ℕ} (b j : Fin m → ℕ) :
    (natIidLaw ν : Measure (ℕ → ℕ)) {x | whiteTotals b x = j} =
      ∏ i, (normalizer (stepWeights ν) (b i) (j i) : ℝ≥0∞) := by
  let e : (Σ i : Fin m, Fin (b i)) ↪ ℕ :=
    ⟨fun p => (finSigmaFinEquiv p : ℕ),
      Fin.val_injective.comp finSigmaFinEquiv.injective⟩
  let read : (ℕ → ℕ) → (Σ i : Fin m, Fin (b i)) → ℕ := fun x p => x (e p)
  let curry := MeasurableEquiv.piCurry (fun (i : Fin m) (_ : Fin (b i)) => ℕ)
  let totals : ((i : Fin m) → Fin (b i) → ℕ) → Fin m → ℕ :=
    fun x i => ∑ j, x i j
  have hread : Measurable read := Measurable.of_eval fun p => measurable_pi_apply (e p)
  have htotals : Measurable totals := measurable_of_countable _
  have hstep : ∀ x, whiteTotals b x = totals (curry (read x)) := by
    intro x
    funext i
    change _ = ∑ j : Fin (b i), x (e ⟨i, j⟩)
    simp [whiteTotals, e, blockStart]
  have hmap : (natIidLaw ν : Measure (ℕ → ℕ)).map read =
      Measure.infinitePi (fun _ : Σ i : Fin m, Fin (b i) => ν.toMeasure) := by
    change (Measure.infinitePi (fun _ : ℕ => ν.toMeasure)).map read = _
    exact Measure.map_infinitePi_infinitePi_of_inj e.injective
  calc
    (natIidLaw ν : Measure (ℕ → ℕ)) {x | whiteTotals b x = j}
        = (((natIidLaw ν : Measure (ℕ → ℕ)).map read).map curry).map totals {j} := by
      rw [Measure.map_apply htotals (measurableSet_singleton _),
        Measure.map_apply curry.measurable (htotals (measurableSet_singleton _)),
        Measure.map_apply hread (curry.measurable (htotals (measurableSet_singleton _)))]
      congr 1
      ext x
      simp [hstep]
    _ = _ := by
      have hcurry : (Measure.infinitePi (fun _ : Σ i : Fin m, Fin (b i) => ν.toMeasure)).map
          curry = Measure.infinitePi (fun i : Fin m =>
            Measure.infinitePi (fun _ : Fin (b i) => ν.toMeasure)) :=
        Measure.infinitePi_map_piCurry (fun (_ : Fin m) _ => ν.toMeasure)
      rw [hmap, hcurry, Measure.infinitePi_eq_pi, Measure.pi_map_pi]
      · rw [Measure.pi_singleton]
        apply Finset.prod_congr rfl
        intro i _
        rw [Measure.infinitePi_eq_pi, Measure.map_apply (measurable_of_countable _)
          (measurableSet_singleton _)]
        exact iid_sumEvent ν _ _
      · intro i
        exact (measurable_of_countable _).aemeasurable

/-- Tightness transports through a measurable map that is continuous almost surely for
each subsequential limit reached along indices tending to infinity. -/
theorem tight_map_of_ae_continuous_at_limits
    {X Y : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure X) (F : X → Y) (hF : Measurable F)
    (hcompact : IsCompact (closure (Set.range P)))
    (hc : ∀ (u : ℕ → ℕ) (Q : ProbabilityMeasure X), Tendsto u atTop atTop →
      Tendsto (P ∘ u) atTop (𝓝 Q) →
        ∀ᵐ x ∂(Q : Measure X), ContinuousAt F x) :
    IsTightMeasureSet (Set.range (fun n => ((P n).map F : Measure Y))) := by
  let R : ℕ → ProbabilityMeasure Y := fun n => (P n).map F
  have hseq (j : ℕ → ℕ) :
      ∃ Q ∈ closure (Set.range R), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (R ∘ j ∘ φ) atTop (𝓝 Q) := by
    by_cases hj : Tendsto j atTop atTop
    · obtain ⟨Q, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq
        (x := P ∘ j) (fun n => subset_closure ⟨j n, rfl⟩)
      have hr := BGW.Probability.tendsto_map_of_ae_continuousAt hlim
        (fun _ => hF.aemeasurable) (hc (j ∘ φ) Q (hj.comp hφ.tendsto_atTop) hlim)
      exact ⟨Q.map F, mem_closure_of_tendsto hr (Eventually.of_forall fun n =>
        ⟨j (φ n), rfl⟩), φ, hφ, hr⟩
    · have hbounded : ∃ M, ∃ᶠ n in atTop, j n < M := by
        by_contra hn
        apply hj
        apply tendsto_atTop.2
        intro M
        by_contra hM
        apply hn
        exact ⟨M, by simpa only [Filter.Frequently, not_lt] using hM⟩
      obtain ⟨M, hM⟩ := hbounded
      have hf : ∃ᶠ n in atTop, ∃ k ∈ Finset.range M, j n = k :=
        hM.mono fun n hn => ⟨j n, Finset.mem_range.mpr hn, rfl⟩
      obtain ⟨k, _, hk⟩ := (frequently_exists_finset _).mp hf
      obtain ⟨φ, hφ, hconst⟩ := extraction_of_frequently_atTop hk
      refine ⟨R k, subset_closure ⟨k, rfl⟩, φ, hφ, ?_⟩
      exact tendsto_const_nhds.congr fun n => by simp [Function.comp_apply, hconst n]
  have hR : IsCompact (closure (Set.range R)) := by
    let : MetricSpace (ProbabilityMeasure Y) :=
      TopologicalSpace.metrizableSpaceMetric _
    apply isCompact_iff_isSeqCompact.mpr
    intro y hy
    have hnear (n : ℕ) : ∃ j, dist (R j) (y n) < 1 / (n + 1 : ℝ) := by
      obtain ⟨_, ⟨j, rfl⟩, h⟩ :=
        Metric.mem_closure_iff.mp (hy n) (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨j, by simpa [dist_comm] using h⟩
    choose j hj using hnear
    obtain ⟨Q, hQ, φ, hφ, hlim⟩ := hseq j
    refine ⟨Q, hQ, φ, hφ, hlim.congr_dist ?_⟩
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => (hj (φ n)).le)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  let : MetricSpace Y := TopologicalSpace.completelyMetrizableMetric _
  let : CompleteSpace Y := TopologicalSpace.complete_completelyMetrizableMetric _
  have h := isTightMeasureSet_of_isCompact_closure hR
  convert h using 1
  ext q
  simp [R, eq_comm]

/-- Marginal limits that are supported on continuous paths give tightness after pairing. -/
theorem tight_pairing
    (P : ℕ → ProbabilityMeasure (D 1 ℝ × D 1 ℝ))
    (F : D 1 ℝ × D 1 ℝ →
      D 1 (ℝ × ℝ))
    (hF : Measurable F) (hcont : ∀ f g : D 1 ℝ,
      Continuous f → Continuous g → ContinuousAt F (f, g))
    (QH QR : ProbabilityMeasure (D 1 ℝ))
    (hH : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 QH))
    (hR : Tendsto (fun n => (P n).map Prod.snd) atTop (𝓝 QR))
    (hHcont : ∀ᵐ f : D 1 ℝ ∂(QH : Measure (D 1 ℝ)), Continuous f)
    (hRcont : ∀ᵐ f : D 1 ℝ ∂(QR : Measure (D 1 ℝ)), Continuous f) :
    IsTightMeasureSet (Set.range (fun n => ((P n).map F : Measure (D 1 (ℝ × ℝ))))) := by
  have ht := fun (R : ℕ → ProbabilityMeasure (D 1 ℝ)) T
      (h : Tendsto R atTop (𝓝 T)) =>
    (BGW.Skorokhod.isTightMeasureSet_iff_isCompact_closure_D (Set.range R)).2
      (h.isCompact_insert_range.of_isClosed_subset isClosed_closure
        (closure_minimal (Set.subset_insert _ _) h.isCompact_insert_range.isClosed))
  have hcompact : IsCompact (closure (Set.range P)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · convert ht _ QH hH using 1
      ext x
      simp [Measure.fst, ProbabilityMeasure.toMeasure_map, eq_comm]
    · convert ht _ QR hR using 1
      ext x
      simp [Measure.snd, ProbabilityMeasure.toMeasure_map, eq_comm]
  apply tight_map_of_ae_continuous_at_limits P F hF hcompact
  intro u Q hu hQ
  have he₁ : Q.map Prod.fst = QH := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hQ) (hH.comp hu)
  have he₂ : Q.map Prod.snd = QR := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hQ) (hR.comp hu)
  have hp₁ : QuasiMeasurePreserving Prod.fst (Q : Measure
      (D 1 ℝ × D 1 ℝ))
      (QH : Measure (D 1 ℝ)) := by
    refine ⟨measurable_fst, ?_⟩
    rw [← ProbabilityMeasure.toMeasure_map, he₁]
  have hp₂ : QuasiMeasurePreserving Prod.snd (Q : Measure
      (D 1 ℝ × D 1 ℝ))
      (QR : Measure (D 1 ℝ)) := by
    refine ⟨measurable_snd, ?_⟩
    rw [← ProbabilityMeasure.toMeasure_map, he₂]
  filter_upwards [hp₁.ae hHcont, hp₂.ae hRcont] with x hx hy
  exact hcont x.1 x.2 hx hy

/-- The marginals of a vector path law determine tightness when their limits have
continuous paths. The left inverse places the map on the actual vector path laws. -/
theorem tight_vector_paths
    (P : ℕ → ProbabilityMeasure (D 1 (ℝ × ℝ)))
    (fst snd : D 1 (ℝ × ℝ) → D 1 ℝ)
    (join : D 1 ℝ × D 1 ℝ → D 1 (ℝ × ℝ))
    (hf : Measurable fst) (hs : Measurable snd) (hj : Measurable join)
    (hid : ∀ x, join (fst x, snd x) = x)
    (hcont : ∀ f g : D 1 ℝ, Continuous f → Continuous g → ContinuousAt join (f, g))
    (QH QR : ProbabilityMeasure (D 1 ℝ))
    (hH : Tendsto (fun n => (P n).map fst) atTop (𝓝 QH))
    (hR : Tendsto (fun n => (P n).map snd) atTop (𝓝 QR))
    (hHcont : ∀ᵐ f : D 1 ℝ ∂(QH : Measure (D 1 ℝ)), Continuous f)
    (hRcont : ∀ᵐ f : D 1 ℝ ∂(QR : Measure (D 1 ℝ)), Continuous f) :
    IsTightMeasureSet (Set.range (fun n => (P n : Measure (D 1 (ℝ × ℝ))))) := by
  let P' (n : ℕ) := (P n).map (fun x => (fst x, snd x))
  have hp := hf.prodMk hs
  have h₁ (n : ℕ) : (P' n).map Prod.fst = (P n).map fst := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P', ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hp]
    rfl
  have h₂ (n : ℕ) : (P' n).map Prod.snd = (P n).map snd := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P', ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hp]
    rfl
  have hj' (n : ℕ) : (P' n).map join = P n := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [P', ProbabilityMeasure.toMeasure_map, Measure.map_map hj hp]
    rw [show join ∘ (fun x => (fst x, snd x)) = id from funext hid, Measure.map_id]
  simpa only [hj'] using tight_pairing P' join hj hcont QH QR
    (show Tendsto (fun n => (P' n).map Prod.fst) atTop (𝓝 QH) by simpa only [h₁] using hH)
    (show Tendsto (fun n => (P' n).map Prod.snd) atTop (𝓝 QR) by simpa only [h₂] using hR)
    hHcont hRcont

/-- Terminal window control implies almost sure continuity at the right endpoint. -/
theorem ae_continuousAt_terminal (Q : ProbabilityMeasure (D 1 ℝ))
    (hQterminal : ∀ {ε η : ℝ}, 0 < ε → 0 < η →
      ∃ δ ∈ Ioo (0 : ℝ) 1,
        (Q : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) < ENNReal.ofReal η) :
    ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt x ⟨1, zero_le_one, le_rfl⟩ := by
  have hnull (ε : ℝ) (hε : 0 < ε) :
      (Q : Measure (D 1 ℝ)) {x | ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
        1 - δ ≤ (t : ℝ) ∧ ε < |x t|} = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro η hη _
    have hηpos : 0 < (η : ℝ) := hη
    obtain ⟨δ, ⟨hδ, hδ1⟩, hsmall⟩ := hQterminal hε hηpos
    calc
      (Q : Measure (D 1 ℝ)) {x | ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
          1 - δ ≤ (t : ℝ) ∧ ε < |x t|} ≤
          (Q : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) := by
        apply measure_mono
        intro x hx
        obtain ⟨t, ht, hxt⟩ := hx δ hδ
        exact ⟨t, ht, hxt⟩
      _ ≤ ENNReal.ofReal (η : ℝ) := hsmall.le
      _ = 0 + η := by simp
  have hgood : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ∀ m : ℕ,
      ∃ δ > 0, ∀ t : Set.Icc (0 : ℝ) 1,
        1 - δ ≤ (t : ℝ) → |x t| ≤ 1 / (m + 1 : ℝ) := by
    rw [ae_all_iff]
    intro m
    have hε : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    have hx : ∀ᵐ x : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
        ¬ ∀ δ > 0, ∃ t : Set.Icc (0 : ℝ) 1,
          1 - δ ≤ (t : ℝ) ∧ 1 / (m + 1 : ℝ) < |x t| :=
      by
        rw [ae_iff]
        simpa only [not_not] using hnull _ hε
    filter_upwards [hx] with x hx
    push Not at hx
    exact hx
  filter_upwards [hgood] with x hx
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨δ, hδ, htail⟩ := hx m
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  rw [Subtype.dist_eq, Real.dist_eq] at ht
  have ht' : 1 - δ ≤ (t : ℝ) := by
    have ht'' := (abs_lt.mp ht).1
    linarith
  have h1 : 1 - δ ≤ (1 : ℝ) := by linarith
  have hv := htail t ht'
  have hv1 := htail ⟨1, zero_le_one, le_rfl⟩ h1
  rw [Real.dist_eq]
  calc
    |x t - x ⟨1, zero_le_one, le_rfl⟩| ≤
        |x t| + |x ⟨1, zero_le_one, le_rfl⟩| := by
      simpa using abs_sub_le (x t) 0 (x ⟨1, zero_le_one, le_rfl⟩)
    _ ≤ 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := add_le_add hv hv1
    _ < ε := by linarith

/-- A sequence of strict interior times approaching the right endpoint. -/
private theorem exists_prefix_times :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, a k < 1) ∧ Tendsto a atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun k => 1 - 1 / (k + 2 : ℝ)
  have ha0 (k : ℕ) : 0 < a k := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hk : (2 : ℝ) ≤ k + 2 := by linarith
    have hki : (0 : ℝ) < k + 2 := by positivity
    have hi : 1 / (k + 2 : ℝ) ≤ 1 / 2 := by
      exact (div_le_div_iff₀ hki (by norm_num)).mpr (by linarith)
    dsimp [a]
    linarith
  have haT (k : ℕ) : a k < 1 := by
    have hi : (0 : ℝ) < 1 / (k + 2 : ℝ) := by positivity
    dsimp [a]
    linarith
  have hlim : Tendsto a atTop (𝓝 1) := by
    have hi := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    have hi' : Tendsto (fun k : ℕ => 1 / (k + 2 : ℝ)) atTop (𝓝 0) := by
      norm_num [Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc] at hi
      simpa only [one_div] using hi
    simpa [a] using tendsto_const_nhds.sub hi'
  exact ⟨a, ha0, haT, hlim⟩

open BGW.ContinuumTrees.BrownianD

/-- A pointwise linear combination of two independent standard bridges is a scaled bridge. -/
theorem gaussian_bridge_add (α : ℝ)
    (addPath : D 1 ℝ × D 1 ℝ → D 1 ℝ) (hadd : Measurable addPath)
    (hEval : ∀ (p : D 1 ℝ × D 1 ℝ) (t : Set.Icc (0 : ℝ) 1),
      addPath p t = p.2 t + α * p.1 t) :
    ((bridgeD 1).prod (bridgeD 1)).map addPath =
      bridgeD ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _⟩ := by
  classical
  let c : ℝ≥0 := ⟨Real.sqrt (1 + α ^ 2), Real.sqrt_nonneg _⟩
  let μ : Measure (D 1 ℝ) := bridgeD 1
  apply ext_of_finiteDimensional (S := Set.univ) dense_univ zero_le_one (Set.mem_univ _)
  intro s _
  let E : D 1 ℝ → s → ℝ := fun f t => f t
  let F : D 1 ℝ × D 1 ℝ → s → ℝ := fun p => E p.2 + α • E p.1
  let G : D 1 ℝ → s → ℝ := fun f => (c : ℝ) • E f
  have hE : Measurable E := Measurable.of_eval fun t => measurable_eval t.val
  have hGE : HasGaussianLaw E μ := (isGaussianProcess_eval_bridgeD 1).hasGaussianLaw s
  have hF : Measure.map E
        (↑(((bridgeD 1).prod (bridgeD 1)).map addPath) : Measure (D 1 ℝ)) =
      Measure.map F (μ.prod μ) := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hE hadd]
    congr 1
    funext p t
    exact hEval p t
  have hG : Measure.map E (bridgeD c : Measure (D 1 ℝ)) = Measure.map G μ := by
    have hscaled (b : ℝ≥0) : Measurable (fun g : C(unitInterval, ℝ) =>
        ofContinuous (T := 1) ((b : ℝ) • g)) :=
      Skorokhod.measurable_ofContinuous.comp (by fun_prop)
    have hg : Measurable G := by
      dsimp only [G]
      fun_prop
    rw [show μ = (bridgeD 1 : Measure (D 1 ℝ)) from rfl, coe_bridgeD c, coe_bridgeD 1,
      Measure.map_map hE (hscaled c), Measure.map_map hg (hscaled 1)]
    congr 1
    funext g t
    change (c : ℝ) * g t = (c : ℝ) * ((1 : ℝ) * g t)
    rw [one_mul]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  change Measure.map E
    (↑(((bridgeD 1).prod (bridgeD 1)).map addPath) : Measure (D 1 ℝ)) =
    Measure.map E (bridgeD c : Measure (D 1 ℝ))
  rw [hF, hG]
  have hGF : HasGaussianLaw F (μ.prod μ) := by
    have h₁ : HasGaussianLaw (fun p : D 1 ℝ × D 1 ℝ => α • E p.1) (μ.prod μ) :=
      ⟨by fun_prop, by
        change IsGaussian (Measure.map ((α • E) ∘ Prod.fst) (μ.prod μ))
        rw [← Measure.map_map (hE.const_smul α) measurable_fst, Measure.map_fst_prod]
        simpa using (hGE.smul α).isGaussian_map⟩
    have h₂ : HasGaussianLaw (fun p : D 1 ℝ × D 1 ℝ => E p.2) (μ.prod μ) :=
      ⟨by fun_prop, by
        rw [← Function.comp_def E Prod.snd, ← Measure.map_map hE measurable_snd,
          Measure.map_snd_prod]
        simpa using hGE.isGaussian_map⟩
    exact ((indepFun_prod (hE.const_smul α) hE).symm.hasGaussianLaw h₂ h₁).add
  have hcenter : (∫ f, E f ∂μ) = 0 := by
    funext t
    trans ∫ f, E f t ∂μ
    · exact ((ContinuousLinearMap.proj (R := ℝ) t).integral_comp_comm
        (hGE.memLp_two.integrable (by norm_num))).symm
    · exact integral_eval_bridgeD 1 t
  apply Measure.ext_of_charFunDual
  funext L
  have hGG : HasGaussianLaw G μ := hGE.smul (c : ℝ)
  rw [hGF.charFunDual_map_eq_fun, hGG.charFunDual_map_eq_fun]
  let Y : D 1 ℝ → ℝ := fun f => L (E f)
  have hY : MemLp Y 2 μ := (hGE.map L).memLp_two
  have hzero : (∫ f, Y f ∂μ) = 0 := by
    dsimp [Y]
    rw [L.integral_comp_comm (hGE.memLp_two.integrable (by norm_num)), hcenter, map_zero]
  simp only [F, G, map_add, map_smul, smul_eq_mul]
  change Complex.exp ((∫ p, Y p.2 + α * Y p.1 ∂(μ.prod μ)) * Complex.I -
      (variance (fun p => Y p.2 + α * Y p.1) (μ.prod μ) : ℂ) / 2) =
    Complex.exp ((∫ f, (c : ℝ) * Y f ∂μ) * Complex.I -
      (variance (fun f => (c : ℝ) * Y f) μ : ℂ) / 2)
  have hm : (∫ p, Y p.2 + α * Y p.1 ∂(μ.prod μ)) = 0 := by
    rw [integral_add ((hY.integrable (by norm_num)).comp_snd μ)
      (((hY.const_mul α).integrable (by norm_num)).comp_fst μ)]
    have hMY : Measurable Y := L.continuous.measurable.comp hE
    rw [integral_const_mul, ← integral_map measurable_snd.aemeasurable hMY.aestronglyMeasurable,
      ← integral_map measurable_fst.aemeasurable hMY.aestronglyMeasurable,
      Measure.map_snd_prod, Measure.map_fst_prod]
    simp [hzero]
  have hv : variance (fun p => Y p.2 + α * Y p.1) (μ.prod μ) =
      variance (fun f => (c : ℝ) * Y f) μ := by
    simp_rw [add_comm (Y _)]
    rw [variance_add_prod (hY.const_mul α) hY, variance_const_mul, variance_const_mul]
    have hc : (c : ℝ) ^ 2 = 1 + α ^ 2 := Real.sq_sqrt (by positivity)
    rw [hc]
    ring
  rw [hm, integral_const_mul, hzero, mul_zero, hv]
/-- Summing consecutive blocks recovers the sum of their concatenation. -/
theorem sum_consecutive_blocks {E : Type*} [AddCommMonoid E] (b : ℕ → ℕ) (w : ℕ → E)
    (m : ℕ) :
    (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range (b i),
      w ((∑ k ∈ Finset.range i, b k) + j)) =
      ∑ j ∈ Finset.range (∑ i ∈ Finset.range m, b i), w j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ b, Finset.sum_range_add, ih]

open BGW.Probability.WeightedBridge (Bridge law weight blockFlattenEquiv blockIndexEquiv
  weight_blockFlatten law_apply)
open scoped BGW.Multitype.TwoType

/-- Block totals of a white bridge, indexed by the black steps. -/
@[no_expose]
def bridgeBlockTotals {N A B : ℕ} (b : Bridge N A) (c : Bridge A B) : Bridge N B :=
  ((blockFlattenEquiv b B).symm c).1

/-- Evaluation of a white bridge block total with the natural-number start and length. -/
theorem bridgeBlockTotals_apply {N A B : ℕ} (b : Bridge N A) (c : Bridge A B) (i : Fin N) :
    (bridgeBlockTotals b c).val i =
      whiteTotals b.val (extendIncrements c.val) i := by
  change (∑ j : Fin (b.val i), c.val (blockIndexEquiv b ⟨i, j⟩)) =
    ∑ j : Fin (b.val i), extendIncrements c.val (blockStart b.val i + j)
  apply Finset.sum_congr rfl
  intro j _
  have h : (blockIndexEquiv b ⟨i, j⟩ : ℕ) = blockStart b.val i + (j : ℕ) := by
    simp [blockIndexEquiv, blockStart]
  rw [← h]
  simp [extendIncrements, (blockIndexEquiv b ⟨i, j⟩).isLt]

/-- Conditional white block totals have the product of the block normalizers as weights. -/
theorem bridgeBlockTotals_atom (v : ℕ → ℝ≥0) {N A B : ℕ}
    (b : Bridge N A) (j : Bridge N B) (hpos : 0 < normalizer v A B) :
    ((law v A B hpos).map (bridgeBlockTotals b)) j =
      (((∏ i, normalizer v (b.val i) (j.val i)) / normalizer v A B : ℝ≥0) : ℝ≥0∞) := by
  classical
  let e := blockFlattenEquiv b B
  rw [PMF.map_apply, ← e.tsum_eq, tsum_fintype, Fintype.sum_sigma]
  have hsum (z : Bridge N B) :
      (∑ q : (∀ i, Bridge (b.val i) (z.val i)),
        if j = bridgeBlockTotals b (e ⟨z, q⟩) then law v A B hpos (e ⟨z, q⟩)
        else 0) =
      if j = z then
        ∑ q : (∀ i, Bridge (b.val i) (z.val i)), law v A B hpos (e ⟨z, q⟩)
      else 0 := by
    have he (q : ∀ i, Bridge (b.val i) (z.val i)) : bridgeBlockTotals b (e ⟨z, q⟩) = z :=
      congrArg Sigma.fst (e.symm_apply_apply ⟨z, q⟩)
    simp only [he]
    split_ifs <;> simp
  simp_rw [hsum]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  simp only [law_apply, e, weight_blockFlatten, ← ENNReal.ofNNReal_finsetSum]
  rw [← Finset.sum_div]
  congr 2
  simp only [normalizer, Fintype.prod_sum]

/-- Assemble a pair bridge by keeping the black increments and taking white block totals. -/
def assembleBridge {N A B : ℕ} (b : Bridge N A) (c : Bridge A B) :
    TwoCoordinateBridge N A B :=
  ⟨fun i => (b.val i, (bridgeBlockTotals b c).val i),
    b.property, (bridgeBlockTotals b c).property⟩

/-- Independently sampling the scalar bridges and assembling them gives the pair bridge law. -/
theorem grouped_bridge_law (w : VertexType → ℕ → ℝ≥0) (N A B : ℕ)
    (hpos : 0 < twoCoordinateNormalizer w N A B)
    (hBlack : 0 < normalizer (w .even) N A) (hWhite : 0 < normalizer (w .odd) A B) :
    twoCoordinateLaw w N A B hpos =
      (law (w .even) N A hBlack).bind fun b =>
        (law (w .odd) A B hWhite).map (assembleBridge b) := by
  classical
  apply PMF.ext
  intro p
  let b₀ := (twoCoordinateBridgeEquiv p).1
  let j := (twoCoordinateBridgeEquiv p).2
  have hm (b : Bridge N A) :
      ((law (w .odd) A B hWhite).map (assembleBridge b)) p =
        if b₀ = b then ((law (w .odd) A B hWhite).map (bridgeBlockTotals b)) j else 0 := by
    simp only [PMF.map_apply]
    by_cases hb : b₀ = b
    · rw [ite_eq_left hb]
      apply tsum_congr
      intro c
      have h : p = assembleBridge b c ↔ j = bridgeBlockTotals b c := by
        rw [← twoCoordinateBridgeEquiv.apply_eq_iff_eq]
        change (b₀, j) = (b, bridgeBlockTotals b c) ↔ _
        simp only [Prod.mk.injEq, hb, true_and]
      simp only [h]
    · rw [ite_eq_right hb]
      have hne (c : Bridge A B) : p ≠ assembleBridge b c := by
        intro h
        apply hb
        exact congrArg (fun x => (twoCoordinateBridgeEquiv x).1) h
      simp [hne]
  rw [PMF.bind_apply, tsum_fintype]
  simp_rw [hm, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), bridgeBlockTotals_atom, law_apply,
    twoCoordinateLaw_apply, twoCoordinateNormalizer_eq_mul, ← weight_twoCoordinateBridgeEquiv]
  rw [← ENNReal.coe_div (mul_ne_zero hBlack.ne' hWhite.ne'), ← ENNReal.coe_mul]
  congr 1
  exact (div_mul_div_comm _ _ _ _).symm

/-- The signed endpoint probabilities of natural iid steps use zero mass at negative sites. -/
theorem iid_prefix_sum (ν : PMF ℕ) (m : ℕ) (z : ℤ) :
    (natIidLaw ν : Measure (ℕ → ℕ)) {x | ((∑ i ∈ Finset.range m, x i : ℕ) : ℤ) = z} =
      if z < 0 then 0 else (normalizer (stepWeights ν) m z.toNat : ℝ≥0∞) := by
  split_ifs with h
  · have he : {x : ℕ → ℕ | ((∑ i ∈ Finset.range m, x i : ℕ) : ℤ) = z} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    rw [he, measure_empty]
  · have he : {x : ℕ → ℕ | ((∑ i ∈ Finset.range m, x i : ℕ) : ℤ) = z} =
        prefixVector m ⁻¹' sumEvent m z.toNat := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, sumEvent, prefixVector, Fin.sum_univ_eq_sum_range]
      omega
    rw [he, ← Measure.map_apply (measurable_prefix m) (Set.to_countable _).measurableSet]
    exact (congrArg (fun ρ : Measure (Fin m → ℕ) => ρ (sumEvent m z.toNat))
      (map_prefix ν.toMeasure m)).trans (iid_sumEvent ν m _)

/-- Gaussian densities with variances near one converge uniformly on bounded position windows. -/
theorem gaussian_near_one (R ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ v y : ℝ, |v - 1| < δ → |y| ≤ R →
      |normalDensity v y - normalDensity 1 y| < ε := by
  let S := Icc (1 / 2 : ℝ) 2 ×ˢ Icc (-R) R
  have hc : ContinuousOn (fun p : ℝ × ℝ => normalDensity p.1 p.2) S := by
    intro p hp
    have hv : 0 < p.1 := (show 0 < (1 / 2 : ℝ) by norm_num).trans_le hp.1.1
    have hd : 2 * p.1 ≠ 0 := by positivity
    have hs : Real.sqrt (2 * Real.pi * p.1) ≠ 0 := by positivity
    have hexp := ((continuousAt_snd.pow 2).neg.div
      (continuousAt_const.mul continuousAt_fst) hd).rexp
    exact (hexp.div ((continuousAt_const.mul continuousAt_fst).sqrt) hs).continuousWithinAt
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun v y hv hy => ?_⟩
  have hvm := abs_lt.mp (hv.trans_le (min_le_right _ _))
  have hp : (v, y) ∈ S := ⟨⟨by linarith, by linarith⟩, abs_le.mp hy⟩
  have hq : ((1 : ℝ), y) ∈ S := ⟨⟨by norm_num, by norm_num⟩, abs_le.mp hy⟩
  apply hclose (v, y) hp (1, y) hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
    max_eq_left (abs_nonneg (v - 1))]
  exact hv.trans_le (min_le_left _ _)

/-- Positivity and the peak at zero give a global bound at variance one. -/
theorem normalDensity_one_bound (x : ℝ) :
    |normalDensity 1 x| ≤ normalDensity 1 0 := by
  unfold normalDensity
  rw [abs_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have h : -(x ^ 2) / (2 * (1 : ℝ)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa using Real.exp_le_one_iff.mpr h

/-- Apply a continuous path map with a convergent deterministic parameter. -/
theorem tendsto_map_with_parameter
    {X C Y : Type*} [MetricSpace X] [MetricSpace C] [MetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C] [BorelSpace C]
    [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology C]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X} {c : ℕ → C} {d : C}
    (hP : Tendsto P atTop (𝓝 Q)) (hc : Tendsto c atTop (𝓝 d))
    {F : X × C → Y} (hF : Continuous F) :
    Tendsto (fun n => (P n).map (fun x => F (x, c n))) atTop (𝓝 (Q.map fun x => F (x, d))) := by
  have hp : Tendsto (fun n => (P n).prod (diracProba (c n))) atTop
      (𝓝 (Q.prod (diracProba d))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      (hP.prodMk_nhds (continuous_diracProba.continuousAt.tendsto.comp hc))
  have hdirac (M : ProbabilityMeasure X) (b : C) :
      (M.prod (diracProba b)).map F = M.map (fun q => F (q, b)) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_prod]
    change Measure.map F ((M : Measure X).prod (Measure.dirac b)) = _
    have hm : Measurable (fun x : X => (x, b)) := measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac, Measure.map_map hF.measurable hm]
    rfl
  simpa only [hdirac] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hF

/-- The constant zero path. -/
def zeroPath : D 1 ℝ := ⟨fun _ => 0, IsCadlag.const⟩

/-- Distance from the zero path is the uniform absolute supremum. -/
theorem dist_zeroPath (f : D 1 ℝ) : dist f zeroPath = ⨆ t, |f t| := by
  apply le_antisymm
  · simpa only [zeroPath, coe_mk, Real.dist_eq, sub_zero] using dist_le_iSup_dist f zeroPath
  · rw [dist_eq_j1Dist, j1Dist]
    let _ : Nonempty (TimeChange 1) := ⟨OrderIso.refl _⟩
    exact le_ciInf fun σ => by
      apply le_max_of_le_right
      simp only [zeroPath, coe_mk, Real.dist_eq, sub_zero, le_rfl]

/-- Append the spatial coefficient and the clock drift as a continuous path. -/
private def parameterPath (b : ℝ × ℝ × ℝ) :
    C(Set.Icc (0 : ℝ) 1, ℝ × ℝ × ℝ) :=
  b.1 • ContinuousMap.const _ (1, 0, 0) +
    b.2.1 • ContinuousMap.const _ (0, 1, 0) +
    b.2.2 • ⟨fun t => (0, 0, (t : ℝ)), by fun_prop⟩

/-- The components retain the coefficients and multiply the drift by time. -/
private theorem parameterPath_apply (b : ℝ × ℝ × ℝ) (t : Set.Icc (0 : ℝ) 1) :
    parameterPath b t = (b.1, b.2.1, b.2.2 * (t : ℝ)) := by
  simp [parameterPath, smul_eq_mul]

private def carrier (p : D 1 (ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    D 1 ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  prodWithCont p.1 (parameterPath p.2)

private theorem continuous_carrier : Continuous carrier :=
  continuous_prodWithCont.comp (continuous_fst.prodMk
    ((((continuous_fst.smul continuous_const).add
      ((continuous_fst.comp continuous_snd).smul continuous_const)).add
      ((continuous_snd.comp continuous_snd).smul continuous_const)).comp continuous_snd))

/-- Recombine both the residual path and its uniform clock error from the vector path law. -/
@[no_expose]
noncomputable def recombineClock (p : D 1 (ℝ × ℝ) × (ℝ × ℝ × ℝ)) : D 1 ℝ × ℝ :=
  (D.postcomp ⟨fun v => v.1.2 + v.2.1 * v.1.1, by fun_prop⟩ (carrier p),
    dist (D.postcomp ⟨fun v => v.2.2.1 * v.1.1 + v.2.2.2, by fun_prop⟩ (carrier p)) zeroPath)

/-- Joint recombination is continuous because all coefficients use a continuous time path. -/
theorem continuous_recombineClock : Continuous recombineClock :=
  ((D.continuous_postcomp _).comp continuous_carrier).prodMk
    (((D.continuous_postcomp _).comp continuous_carrier).dist continuous_const)

/-- Evaluation of the recombined residual. -/
theorem recombineClock_fst (p : D 1 (ℝ × ℝ) × (ℝ × ℝ × ℝ)) (t : Set.Icc (0 : ℝ) 1) :
    (recombineClock p).1 t = (p.1 t).2 + p.2.1 * (p.1 t).1 := by
  simp [recombineClock, carrier, parameterPath_apply]

/-- Evaluation of the recombined uniform clock error. -/
theorem recombineClock_snd (p : D 1 (ℝ × ℝ) × (ℝ × ℝ × ℝ)) :
    (recombineClock p).2 = ⨆ t, |p.2.2.1 * (p.1 t).1 + p.2.2.2 * (t : ℝ)| := by
  simp [recombineClock, dist_zeroPath, carrier, parameterPath_apply]

/-- Grouping independent white steps by the black increments gives an iid row. -/
theorem grouped_iid_law (μ ν : PMF ℕ)
    (G : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ × ℕ) (hGm : Measurable G)
    (hG : ∀ ω i, G ω i = (ω.1 i, ∑ j ∈ Finset.range (ω.1 i),
      ω.2 ((∑ k ∈ Finset.range i, ω.1 k) + j))) :
    ∃ Q : ProbabilityMeasure (ℕ × ℕ),
      (∀ p, (Q : Measure (ℕ × ℕ)) {p} =
        (twoCoordinateStepWeight
          (fun c => if c = .even then stepWeights μ else stepWeights ν) p : ℝ≥0∞)) ∧
      ((((natIidLaw μ).prod (natIidLaw ν)).map G : ProbabilityMeasure (ℕ → ℕ × ℕ)) :
        Measure (ℕ → ℕ × ℕ)) =
        Measure.infinitePi fun _ : ℕ => (Q : Measure (ℕ × ℕ)) := by
  classical
  let P := ((natIidLaw μ).prod (natIidLaw ν)).map G
  let ev : (ℕ → ℕ × ℕ) → ℕ × ℕ := fun x => x 0
  let Q := P.map ev
  let w : VertexType → ℕ → ℝ≥0 :=
    fun c => if c = .even then stepWeights μ else stepWeights ν
  have hprefixAtom (m : ℕ) (p : Fin m → ℕ × ℕ) :
      ((P : Measure (ℕ → ℕ × ℕ)).map (prefixVector m)) {p} =
        ∏ i, (twoCoordinateStepWeight w (p i) : ℝ≥0∞) := by
    let b : Fin m → ℕ := fun i => (p i).1
    let j : Fin m → ℕ := fun i => (p i).2
    have hblack : (natIidLaw μ : Measure (ℕ → ℕ)) (prefixVector m ⁻¹' {b}) =
        ∏ i, μ (b i) := by
      rw [← Measure.map_apply (measurable_prefix m) (measurableSet_singleton b)]
      change ((Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map (prefixVector m)) {b} = _
      rw [map_prefix, Measure.pi_singleton]
      simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hpre : (prefixVector m ∘ G) ⁻¹' {p} =
        (prefixVector m ⁻¹' {b}) ×ˢ {x | whiteTotals b x = j} := by
      ext ω
      change (prefixVector m (G ω) = p) ↔
        prefixVector m ω.1 = b ∧ whiteTotals b ω.2 = j
      have hw (h : prefixVector m ω.1 = b) (i : Fin m) :
          (G ω i).2 = whiteTotals b ω.2 i := by
        rw [← h]
        simp only [hG, whiteTotals, blockStart, prefixVector,
          Fin.val_castLE, Fin.sum_univ_eq_sum_range]
        exact (Fin.sum_univ_eq_sum_range
          (fun j => ω.2 ((∑ k ∈ Finset.range (i : ℕ), ω.1 k) + j)) (ω.1 i)).symm
      constructor
      · intro h
        have hb : prefixVector m ω.1 = b :=
          funext fun i => by
            simpa only [prefixVector, hG] using congrArg Prod.fst (congrFun h i)
        exact ⟨hb, funext fun i => (hw hb i).symm.trans (congrArg Prod.snd (congrFun h i))⟩
      · rintro ⟨hb, hj⟩
        funext i
        apply Prod.ext
        · simpa only [prefixVector, hG] using congrFun hb i
        · exact (hw hb i).trans (congrFun hj i)
    simp only [P, ProbabilityMeasure.toMeasure_map,
      Measure.map_map (measurable_prefix m) hGm,
      ProbabilityMeasure.toMeasure_prod]
    rw [Measure.map_apply ((measurable_prefix m).comp hGm)
      (measurableSet_singleton _), hpre, Measure.prod_prod, hblack, whiteTotals_atom,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp [w, b, j, twoCoordinateStepWeight, stepWeights, ENNReal.coe_toNNReal,
      PMF.apply_ne_top]
  have hQ (p : ℕ × ℕ) : (Q : Measure (ℕ × ℕ)) {p} =
      (twoCoordinateStepWeight w p : ℝ≥0∞) := by
    have he : ev = (fun x : Fin 1 → ℕ × ℕ => x 0) ∘ prefixVector 1 := rfl
    rw [ProbabilityMeasure.toMeasure_map, he,
      ← Measure.map_map (measurable_pi_apply (0 : Fin 1)) (measurable_prefix 1),
      Measure.map_apply (measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton _)]
    have hset : (fun x : Fin 1 → ℕ × ℕ => x 0) ⁻¹' {p} = {fun _ => p} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h => funext fun i => (congrArg x (Subsingleton.elim i 0)).trans h,
        fun h => congrFun h 0⟩
    rw [hset, hprefixAtom]
    simp
  refine ⟨Q, hQ, ?_⟩
  have hprefix (m : ℕ) : (P : Measure (ℕ → ℕ × ℕ)).map (prefixVector m) =
      (Measure.infinitePi (fun _ : ℕ => (Q : Measure (ℕ × ℕ)))).map (prefixVector m) := by
    rw [map_prefix]
    apply Measure.ext_of_singleton
    intro p
    rw [hprefixAtom, Measure.pi_singleton]
    simp only [hQ]
  apply (Measure.isProjectiveLimit_infinitePi (fun _ : ℕ => (Q : Measure (ℕ × ℕ)))).unique
    ?_ |>.symm
  intro I
  let m := I.sup id + 1
  let read : (Fin m → ℕ × ℕ) → I → ℕ × ℕ := fun x i =>
    x ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  have hread : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
  have he : I.restrict (π := fun _ : ℕ => ℕ × ℕ) = read ∘ prefixVector m := rfl
  rw [he, ← Measure.map_map hread (measurable_prefix m), hprefix,
    Measure.map_map hread (measurable_prefix m), ← he, Measure.infinitePi_map_restrict]

/-- The absolute supremum is measurable after a measurable path observation. -/
theorem measurable_path_sup {X : Type*} [MeasurableSpace X] {F : X → D 1 ℝ}
    (hF : Measurable F) : Measurable (fun x => ⨆ t, |F x t|) := by
  have h := ((continuous_id.dist (continuous_const (y := zeroPath))).measurable.comp hF)
  simpa only [Function.comp_def, id_eq, dist_zeroPath] using h

/-- Pairing continuous paths preserves continuity in the J1 topology. -/
theorem continuousAt_pair_eval {T : ℝ} {f g : D T ℝ}
    (pair : D T ℝ × D T ℝ → D T (ℝ × ℝ))
    (heval : ∀ p t, pair p t = (p.1 t, p.2 t))
    (hf : Continuous f) (hg : Continuous g) : ContinuousAt pair (f, g) := by
  have hfirst := tendsto_iSup_dist_of_tendsto_ofContinuous
    (f := ⟨f, hf⟩) (show Tendsto Prod.fst (𝓝 (f, g)) (𝓝 f) from continuousAt_fst)
  have hsecond := tendsto_iSup_dist_of_tendsto_ofContinuous
    (f := ⟨g, hg⟩) (show Tendsto Prod.snd (𝓝 (f, g)) (𝓝 g) from continuousAt_snd)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hmax : Tendsto (fun p : D T ℝ × D T ℝ =>
      max (⨆ t, dist (p.1 t) (f t)) (⨆ t, dist (p.2 t) (g t))) (𝓝 (f, g)) (𝓝 0) := by
    simpa only [ContinuousMap.coe_mk, max_self] using hfirst.max hsecond
  apply squeeze_zero (fun _ => dist_nonneg) _ hmax
  intro p
  refine (dist_le_iSup_dist _ _).trans ?_
  by_cases hT : 0 ≤ T
  · let _ : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
    apply ciSup_le
    intro t
    rw [heval p t, heval (f, g) t, Prod.dist_eq]
    exact max_le_max (le_ciSup (bddAbove_range_dist p.1 f (OrderIso.refl _)) t)
      (le_ciSup (bddAbove_range_dist p.2 g (OrderIso.refl _)) t)
  · have hempty : IsEmpty (Set.Icc (0 : ℝ) T) :=
      ⟨fun t => hT (t.2.1.trans t.2.2)⟩
    rw [@iSup_of_empty' ℝ _ _ hempty, @iSup_of_empty' ℝ _ _ hempty,
      @iSup_of_empty' ℝ _ _ hempty, max_self]

/-- Block grouping is measurable, including when block lengths depend on the first row. -/
theorem measurable_grouped (G : (ℕ → ℕ) × (ℕ → ℕ) → ℕ → ℕ × ℕ)
    (hG : ∀ ω i, G ω i = (ω.1 i, ∑ j ∈ Finset.range (ω.1 i),
      ω.2 ((∑ k ∈ Finset.range i, ω.1 k) + j))) : Measurable G := by
  rw [show G = _ from funext fun ω => funext fun i => hG ω i]
  apply Measurable.of_eval
  intro i
  have hlen : Measurable (fun ω : (ℕ → ℕ) × (ℕ → ℕ) => ω.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  apply hlen.prodMk
  let block : (ℕ → ℕ) × (ℕ × ℕ) → ℕ :=
    fun p => ∑ j ∈ Finset.range p.2.1, p.1 (p.2.2 + j)
  have hblock : Measurable block := measurable_from_prod_countable_left fun p => by
    change Measurable (fun w : ℕ → ℕ => ∑ j ∈ Finset.range p.1, w (p.2 + j))
    exact Finset.measurable_sum _ fun j _ => measurable_pi_apply (p.2 + j)
  have hstart : Measurable (fun ω : (ℕ → ℕ) × (ℕ → ℕ) =>
      ∑ k ∈ Finset.range i, ω.1 k) :=
    Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).comp measurable_fst
  exact hblock.comp (measurable_snd.prodMk (hlen.prodMk hstart))

end BGW.Multitype.TwoType.JointBridgeLimitAux
