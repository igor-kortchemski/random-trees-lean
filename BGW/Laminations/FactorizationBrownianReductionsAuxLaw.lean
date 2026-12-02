/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.FactorizationBrownianReductionsAuxCoding
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Laws of finite random compacts and parity counts

Pushforwards of finite probability mass functions, and the transfer of weak convergence between
two such pushforwards that are close outside a vanishing region of the limit law. The parity
counts of the vertex list are also recorded here. All statements are implementation support for
the [FerayKortchemski2018] reductions.
-/

@[expose] public section

open MeasureTheory Filter Topology
open BGW BGW.Combinatorics BGW.Multitype.TwoType
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction

namespace BGW.Laminations.LongCycleFactorization.AuxLaw

/-- Parity filters of shifted vertex blocks. -/
private theorem parity_length_filter_blocks (ts : List PlaneTree) (r : ℕ) (hr : r < 2)
    (f : ℕ → ℕ) :
    (((ts.mapIdx fun i t => t.vertices.map (List.cons (f i))).flatten).filter
      fun u => u.length % 2 = r).length =
    (ts.map fun t => ((t.vertices.filter
      fun u => u.length % 2 = (r + 1) % 2)).length).sum := by
  induction ts generalizing r f with
  | nil => rfl
  | cons s ts ih =>
      simp only [List.mapIdx_cons, List.flatten_cons, List.filter_append,
        List.length_append, List.map_cons, List.sum_cons]
      rw [ih r hr fun i => f (i + 1)]
      congr 1
      simp only [List.filter_map, Function.comp_def, List.length_map, List.length_cons]
      apply congrArg List.length
      apply List.filter_congr
      intro u hu
      simp only [decide_eq_decide]
      omega

/-- Parity filters of the vertex list have the lengths of the parity-degree words. -/
theorem parity_length_filter_vertices (t : PlaneTree) :
    (t.vertices.filter fun u => u.length % 2 = 0).length = (parityDegrees t).1.length ∧
      (t.vertices.filter fun u => u.length % 2 = 1).length = (parityDegrees t).2.length := by
  induction t with
  | node ts ih =>
      constructor
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_true, ite_true, List.length_cons, parityDegrees_node,
          List.length_flatten]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 0).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (0 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parity_length_filter_blocks ts 0 (by decide) id
        rw [hb]
        simp only [Nat.zero_add, Nat.one_mod, List.map_map, Function.comp_def]
        congr 1
        apply congrArg List.sum
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).2
      · simp only [BGW.PlaneTree.vertices_node, List.filter_cons, List.length_nil,
          Nat.zero_mod, decide_eq_true_eq, parityDegrees_node, List.length_flatten]
        rw [ite_eq_right (by decide)]
        have hb : (((ts.mapIdx fun i t => t.vertices.map (List.cons i)).flatten).filter
            fun u => u.length % 2 = 1).length =
            (ts.map fun t => ((t.vertices.filter
              fun u => u.length % 2 = (1 + 1) % 2)).length).sum := by
          simpa only [id_eq] using parity_length_filter_blocks ts 1 (by decide) id
        rw [hb]
        norm_num only [Nat.add_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add]
        apply congrArg List.sum
        simp only [List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro t ht
        exact (ih t ht).1

noncomputable section

/-- The law of `g` under a probability mass function. -/
def pmfLaw {β X : Type*} [MeasurableSpace X] (p : PMF β) (g : β → X) : ProbabilityMeasure X :=
  ⟨(p.map g).toMeasure, inferInstance⟩

/-- Integrals against a finite pushforward law are finite weighted sums. -/
private theorem integral_pmfLaw {β X : Type*} [Fintype β] [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (p : PMF β) (g : β → X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(pmfLaw p g : Measure X) = ∑ b, (p b).toReal * f (g b) := by
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass β := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hg : Measurable g := measurable_from_top
  change ∫ x, f x ∂(p.map g).toMeasure = _
  rw [← PMF.toMeasure_map g p hg, integral_map hg.aemeasurable f.continuous.aestronglyMeasurable,
    PMF.integral_eq_sum]
  simp [smul_eq_mul]

/-- The weights of a finite probability mass function sum to one. -/
private theorem sum_toReal_pmf {β : Type*} [Fintype β] (p : PMF β) : ∑ b, (p b).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype (fun b => p b)] at h
  rw [← ENNReal.toReal_sum (fun b _ => p.apply_ne_top b), h, ENNReal.toReal_one]

/-- Transfer of weak convergence between two finite pushforwards whose values are close, up to a
continuous error vanishing almost surely under the limit and a uniformly vanishing error. -/
theorem tendsto_pmfLaw_of_close {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {β : ℕ → Type*} [∀ n, Fintype (β n)] (p : ∀ n, PMF (β n))
    (g h : ∀ n, β n → X) (μ : ProbabilityMeasure X) (φ : X → ℝ) (hφ : Continuous φ)
    (hφμ : ∀ᵐ x ∂(μ : Measure X), φ x = 0) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hclose : ∀ n b, dist (h n b) (g n b) ≤ φ (g n b) + ε n)
    (hg : Tendsto (fun n => pmfLaw (p n) (g n)) atTop (𝓝 μ)) :
    Tendsto (fun n => pmfLaw (p n) (h n)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hg ⊢
  intro f
  suffices hdiff : Tendsto (fun n => ∫ x, f x ∂(pmfLaw (p n) (h n) : Measure X) -
      ∫ x, f x ∂(pmfLaw (p n) (g n) : Measure X)) atTop (𝓝 0) by
    simpa using hdiff.add (hg f)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 2) (half_pos hη)
  set M := ‖f‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg f
  let ψ0 : C(X, ℝ) := ⟨fun x => min 1 (|φ x| * (2 / δ)),
    continuous_const.min (hφ.abs.mul continuous_const)⟩
  let ψ : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ψ0
  have hψ (x : X) : ψ x = min 1 (|φ x| * (2 / δ)) := rfl
  have hψ0 (x : X) : 0 ≤ ψ x := by
    rw [hψ]
    exact le_min zero_le_one (by positivity)
  have hψμ : ∫ x, ψ x ∂(μ : Measure X) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hφμ] with x hx
    simp [hψ, hx]
  have hψt := hg ψ
  rw [hψμ] at hψt
  have hK : 0 < η / (4 * (M + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hε.eventually (gt_mem_nhds (half_pos hδ))).and
    (hψt.eventually (gt_mem_nhds hK)))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN n hn
  rw [integral_pmfLaw] at h2
  rw [integral_pmfLaw, integral_pmfLaw, Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  have hpoint (b : β n) : |f (h n b) - f (g n b)| ≤ η / 2 + 2 * M * ψ (g n b) := by
    by_cases hb : |φ (g n b)| < δ / 2
    · have hd : dist (h n b) (g n b) < δ := by
        have := hclose n b
        have := le_abs_self (φ (g n b))
        linarith
      have := hδf hd
      rw [Real.dist_eq] at this
      have := hψ0 (g n b)
      nlinarith
    · have hψ1 : ψ (g n b) = 1 := by
        rw [hψ]
        apply min_eq_left
        have : δ / 2 ≤ |φ (g n b)| := not_lt.mp hb
        rw [show |φ (g n b)| * (2 / δ) = |φ (g n b)| / (δ / 2) by field_simp]
        exact (one_le_div (half_pos hδ)).mpr this
      rw [hψ1]
      have e1 := f.norm_coe_le_norm (h n b)
      have e2 := f.norm_coe_le_norm (g n b)
      rw [Real.norm_eq_abs] at e1 e2
      have := abs_sub (f (h n b)) (f (g n b))
      linarith [abs_nonneg (f (h n b))]
  calc |∑ b, ((p n b).toReal * f (h n b) - (p n b).toReal * f (g n b))|
      ≤ ∑ b, (p n b).toReal * |f (h n b) - f (g n b)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro b _
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ b, (p n b).toReal * (η / 2 + 2 * M * ψ (g n b)) := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hpoint b) ENNReal.toReal_nonneg
    _ = η / 2 + 2 * M * ∑ b, (p n b).toReal * ψ (g n b) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
    _ < η := by
        have hS := h2
        have hpos : 0 ≤ ∑ b, (p n b).toReal * ψ (g n b) :=
          Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg (hψ0 _)
        have : 2 * M * ∑ b, (p n b).toReal * ψ (g n b) ≤ 2 * M * (η / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hS.le (by positivity)
        have h3 : 2 * M * (η / (4 * (M + 1))) < η / 2 := by
          rw [show 2 * M * (η / (4 * (M + 1))) = (η / 2) * (M / (M + 1)) by field_simp; ring]
          apply mul_lt_of_lt_one_right (half_pos hη)
          rw [div_lt_one (by positivity)]
          linarith
        linarith

/-- Measures of measurable sets under a finite pushforward law are finite weighted sums. -/
private theorem measure_pmfLaw_toReal {β X : Type*} [Fintype β] [MeasurableSpace X] (p : PMF β)
    (g : β → X) {s : Set X} (hs : MeasurableSet s) :
    ((pmfLaw p g : Measure X) s).toReal = ∑ b, (p b).toReal * s.indicator 1 (g b) := by
  let _ : MeasurableSpace β := ⊤
  have : MeasurableSingletonClass β := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  change ((p.map g).toMeasure s).toReal = _
  rw [PMF.toMeasure_map_apply g p s measurable_from_top hs, p.toMeasure_apply_fintype,
    ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro b _
    by_cases hb : g b ∈ s <;> simp [Set.indicator, hb]
  · intro b _
    by_cases hb : g b ∈ s <;> simp [Set.indicator, hb, p.apply_ne_top]

/-- Transfer of weak convergence between two finite pushforwards whose values are close whenever
the reference value lies in an open set of full limit measure. -/
theorem tendsto_pmfLaw_of_open_close {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {β : ℕ → Type*} [∀ n, Fintype (β n)]
    (p : ∀ n, PMF (β n)) (g h : ∀ n, β n → X) (μ : ProbabilityMeasure X)
    (hU : ∀ η > 0, ∃ U : Set X, IsOpen U ∧ (∀ᵐ x ∂(μ : Measure X), x ∈ U) ∧
      ∀ n b, g n b ∈ U → dist (h n b) (g n b) ≤ η)
    (hg : Tendsto (fun n => pmfLaw (p n) (g n)) atTop (𝓝 μ)) :
    Tendsto (fun n => pmfLaw (p n) (h n)) atTop (𝓝 μ) := by
  have hg' := hg
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hg ⊢
  intro f
  suffices hdiff : Tendsto (fun n => ∫ x, f x ∂(pmfLaw (p n) (h n) : Measure X) -
      ∫ x, f x ∂(pmfLaw (p n) (g n) : Measure X)) atTop (𝓝 0) by
    simpa using hdiff.add (hg f)
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (η / 2) (half_pos hη)
  obtain ⟨U, hUo, hUμ, hUc⟩ := hU (δ / 2) (half_pos hδ)
  set M := ‖f‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg f
  have hμU : (μ : Measure X) Uᶜ = 0 := ae_iff.mp hUμ
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hg' hUo.isClosed_compl
  rw [hμU] at hlim
  have hK : 0 < η / (4 * (M + 1)) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt
    (hlim.trans_lt (ENNReal.ofReal_pos.mpr hK)))
  refine ⟨N, fun n hn => ?_⟩
  have hmeas : ∑ b, (p n b).toReal * Uᶜ.indicator 1 (g n b) < η / (4 * (M + 1)) := by
    rw [← measure_pmfLaw_toReal _ _ hUo.isClosed_compl.measurableSet]
    have hne : (pmfLaw (p n) (g n) : Measure X) Uᶜ ≠ ⊤ := measure_ne_top _ _
    have h1 := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).mpr (hN n hn)
    rwa [ENNReal.toReal_ofReal hK.le] at h1
  have hind0 (b : β n) : 0 ≤ Uᶜ.indicator (1 : X → ℝ) (g n b) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [integral_pmfLaw, integral_pmfLaw, Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  have hpoint (b : β n) :
      |f (h n b) - f (g n b)| ≤ η / 2 + 2 * M * Uᶜ.indicator (1 : X → ℝ) (g n b) := by
    by_cases hb : g n b ∈ U
    · have hd : dist (h n b) (g n b) < δ := (hUc n b hb).trans_lt (half_lt_self hδ)
      have := hδf hd
      rw [Real.dist_eq] at this
      have := hind0 b
      nlinarith
    · have hone : Uᶜ.indicator (1 : X → ℝ) (g n b) = 1 := by simp [Set.indicator, hb]
      rw [hone]
      have e1 := f.norm_coe_le_norm (h n b)
      have e2 := f.norm_coe_le_norm (g n b)
      rw [Real.norm_eq_abs] at e1 e2
      have := abs_sub (f (h n b)) (f (g n b))
      linarith [abs_nonneg (f (h n b))]
  calc |∑ b, ((p n b).toReal * f (h n b) - (p n b).toReal * f (g n b))|
      ≤ ∑ b, (p n b).toReal * |f (h n b) - f (g n b)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        apply Finset.sum_congr rfl
        intro b _
        rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ b, (p n b).toReal * (η / 2 + 2 * M * Uᶜ.indicator (1 : X → ℝ) (g n b)) := by
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left (hpoint b) ENNReal.toReal_nonneg
    _ = η / 2 + 2 * M * ∑ b, (p n b).toReal * Uᶜ.indicator (1 : X → ℝ) (g n b) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal_pmf, one_mul]
        rw [Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
    _ < η := by
        have : 2 * M * ∑ b, (p n b).toReal * Uᶜ.indicator (1 : X → ℝ) (g n b) ≤
            2 * M * (η / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hmeas.le (by positivity)
        have h3 : 2 * M * (η / (4 * (M + 1))) < η / 2 := by
          rw [show 2 * M * (η / (4 * (M + 1))) = (η / 2) * (M / (M + 1)) by field_simp; ring]
          apply mul_lt_of_lt_one_right (half_pos hη)
          rw [div_lt_one (by positivity)]
          linarith
        linarith

end

end BGW.Laminations.LongCycleFactorization.AuxLaw
