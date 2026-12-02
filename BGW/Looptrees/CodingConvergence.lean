/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import BGW.Looptrees.CodingConvergenceAux2
public import BGW.Looptrees.DiscreteComparison
public import BGW.Looptrees.ExcursionQuotient
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Deterministic Gromov–Hausdorff convergence of coded looptrees

This module derives the normalization and spectral properties of a Skorokhod
limit of normalized Łukasiewicz paths, matches the discrete and continuous
coding distances, and transfers the resulting convergence to the discrete
looptrees and their quotients.
-/

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
open BGW.Skorokhod

namespace BGW.Looptrees

open BGW.PlaneTree
open BGW.Looptrees.AncestorMatchingAux
open BGW.MetricMeasure GromovHausdorff

/-- All pairs within ONE index of the aligned floor, including the floor
itself. Terminal t=1 uses the last vertex, not a nonexistent vertex N.
[CurienKortchemski2014] l. 1044,1068–1075; blueprint §5(6). -/
def codingCorrespondence (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (e : LoopExcursion) (σ : TimeChange 1) :
    Set (CodedLooptree e × ScaledMetric (reciprocalScale B hB) (LoopPrimePoint τ)) :=
  {p | ∃ (t : unitInterval) (i : Fin τ.size),
    p.1 = looptreeProjection e t ∧
    p.2 = ScaledMetric.toScaled (reciprocalScale B hB) ⟨τ.dfsEquiv i⟩ ∧
    |(i : ℤ) - (⌊(τ.size : ℝ) * (σ t : ℝ)⌋₊ : ℤ)| ≤ 1}

/-- Both projections of the correspondence are onto, even for the
singleton and terminal time; [CurienKortchemski2014] l. 1044, blueprint §5(6). -/
theorem codingCorrespondence_surjective (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (e : LoopExcursion) (σ : TimeChange 1) :
    (∀ x, ∃ y, (x,y) ∈ codingCorrespondence τ B hB e σ) ∧
    (∀ y, ∃ x, (x,y) ∈ codingCorrespondence τ B hB e σ) := by
  have hN : 0 < τ.size := τ.size_pos
  constructor
  · intro x
    obtain ⟨t, rfl⟩ := looptreeProjection_surjective e x
    let q := ⌊(τ.size : ℝ) * (σ t : ℝ)⌋₊
    have hq : q ≤ τ.size := by
      apply Nat.floor_le_of_le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (σ t).2.2
        (Nat.cast_nonneg (α := ℝ) τ.size)
    let i : Fin τ.size := ⟨min q (τ.size - 1), by omega⟩
    refine ⟨ScaledMetric.toScaled (reciprocalScale B hB) ⟨τ.dfsEquiv i⟩, ?_⟩
    refine ⟨t, i, rfl, rfl, ?_⟩
    change |(i : ℤ) - (q : ℤ)| ≤ 1
    by_cases hle : q ≤ τ.size - 1
    · simp [i, min_eq_left hle]
    · have hql : τ.size - 1 ≤ q := by omega
      have hqN : q = τ.size := by omega
      simp [i, hqN, Nat.cast_sub hN]
  · intro y
    let v : τ.Vertex := (ScaledMetric.ofScaled (reciprocalScale B hB) y).val
    let i : Fin τ.size := τ.dfsEquiv.symm v
    let t : unitInterval := σ.symm (vertexTime τ i)
    refine ⟨looptreeProjection e t, t, i, rfl, ?_, ?_⟩
    · apply LoopPrimePoint.ext
      exact (τ.dfsEquiv.apply_symm_apply v).symm
    · change |(i : ℤ) -
        (⌊(τ.size : ℝ) * (σ (σ.symm (vertexTime τ i)) : ℝ)⌋₊ : ℤ)| ≤ 1
      rw [σ.apply_symm_apply]
      change |(i : ℤ) - (⌊(τ.size : ℝ) * ((i : ℝ) / τ.size)⌋₊ : ℤ)| ≤ 1
      rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'), Nat.floor_natCast]
      simp

private theorem adjacent_forward_dist_le (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (i j : Fin τ.size) (hij : i.1 + 1 = j.1) :
    dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ / B ≤
      ((τ.treeHeight : ℝ) + 2) / B := by
  have hjlt : i.1 + 1 < τ.size := by omega
  have hs := dist_loopPrime_succ_le τ i hjlt
  have hji : (⟨i.1 + 1, hjlt⟩ : Fin τ.size) = j := by ext; exact hij
  rw [hji] at hs
  have hhi : τ.height i ≤ τ.treeHeight := Finset.le_sup (Finset.mem_univ i)
  have hhj : τ.height j ≤ τ.treeHeight := Finset.le_sup (Finset.mem_univ j)
  have hz : ((loopPrimeGraph τ).dist ⟨τ.dfsEquiv i⟩ ⟨τ.dfsEquiv j⟩ : ℤ) ≤
      (τ.treeHeight : ℤ) + 2 := hs.trans (by omega)
  have hr : dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ ≤
      (τ.treeHeight : ℝ) + 2 := by
    rw [dist_loopPrime_eq]
    exact_mod_cast hz
  exact (div_le_div_iff_of_pos_right hB).mpr hr

/-- One-index offsets cost at most (H+2)/B using slice A's signed
successor bound; [CurienKortchemski2014] l. 1070–1075; blueprint §5(6). -/
theorem adjacent_index_dist_le (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (i j : Fin τ.size) (hij : |(i : ℤ) - (j : ℤ)| ≤ 1) :
    dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ / B ≤
      ((τ.treeHeight : ℝ) + 2) / B := by
  have hcases : i = j ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
    by_cases heq : i = j
    · exact Or.inl heq
    · have hij' : i.1 ≠ j.1 := fun h => heq (Fin.ext h)
      have hz := abs_le.mp hij
      right
      omega
  rcases hcases with rfl | hij' | hji
  · simp
    positivity
  · exact adjacent_forward_dist_le τ B hB i j hij'
  · rw [dist_comm]
    exact adjacent_forward_dist_le τ B hB j i hji

private theorem stepPath_vertexTime' (τ : PlaneTree) (B : ℝ) (i : Fin τ.size) :
    stepPath τ.increments B (vertexTime τ i) = (τ.lukasiewicz i : ℝ) / B := by
  change ((τ.increments.take
    ⌊(τ.increments.length : ℝ) * ((i : ℝ) / τ.size)⌋₊).sum : ℝ) / B = _
  rw [τ.length_increments, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr τ.size_pos.ne'),
    Nat.floor_natCast]
  rfl

private theorem vertexTime_floor_error_le (τ : PlaneTree) (i : Fin τ.size)
    (σ : TimeChange 1) (t : unitInterval)
    (hi : |(i : ℤ) - (⌊(τ.size : ℝ) * (σ t : ℝ)⌋₊ : ℤ)| ≤ 1) :
    |(vertexTime τ i : ℝ) - (σ t : ℝ)| ≤ 2 / τ.size := by
  let q := ⌊(τ.size : ℝ) * (σ t : ℝ)⌋₊
  have hN : (0 : ℝ) < τ.size := Nat.cast_pos.mpr τ.size_pos
  have hiq : |(i : ℤ) - (q : ℤ)| ≤ 1 := hi
  have hiqR : |(i : ℝ) - (q : ℝ)| ≤ 1 := by exact_mod_cast hiq
  have hqlo : (q : ℝ) ≤ (τ.size : ℝ) * (σ t : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (σ t).2.1)
  have hqhi : (τ.size : ℝ) * (σ t : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqR : |(q : ℝ) - (τ.size : ℝ) * (σ t : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  change |(i : ℝ) / τ.size - (σ t : ℝ)| ≤ 2 / τ.size
  rw [show (i : ℝ) / τ.size - (σ t : ℝ) =
      ((i : ℝ) - (τ.size : ℝ) * (σ t : ℝ)) / τ.size by field_simp,
    abs_div, abs_of_pos hN]
  apply (div_le_div_iff_of_pos_right hN).mpr
  calc
    |(i : ℝ) - (τ.size : ℝ) * (σ t : ℝ)| =
        |((i : ℝ) - q) + ((q : ℝ) - (τ.size : ℝ) * (σ t : ℝ))| := by ring_nf
    _ ≤ |(i : ℝ) - q| + |(q : ℝ) - (τ.size : ℝ) * (σ t : ℝ)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add hiqR hqR
    _ = 2 := by norm_num

private theorem bddAbove_range_abs' (u f : D 1 ℝ) (σ : TimeChange 1) :
    BddAbove (Set.range fun t : unitInterval => |u (σ t) - f t|) := by
  obtain ⟨Cu, hu⟩ := Metric.isBounded_range_iff.mp (isBounded_range u)
  obtain ⟨Cf, hf⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨Cu + dist (u 0) (f 0) + Cf, ?_⟩
  rintro x ⟨t, rfl⟩
  change |u (σ t) - f t| ≤ Cu + dist (u 0) (f 0) + Cf
  rw [← Real.dist_eq]
  calc
    dist (u (σ t)) (f t) ≤ dist (u (σ t)) (u 0) + dist (u 0) (f 0) +
        dist (f 0) (f t) := dist_triangle4 _ _ _ _
    _ ≤ Cu + dist (u 0) (f 0) + Cf := by
      gcongr
      · exact hu (σ t) 0
      · exact hf 0 t

private theorem aligned_moving_eval_sub (u : ℕ → D 1 ℝ) (f : D 1 ℝ)
    (σ : ℕ → TimeChange 1) (halign : JumpAligned u f σ) (q : ℕ → unitInterval) :
    Tendsto (fun n => u n (σ n (q n)) - f (q n)) atTop (𝓝 0) := by
  have herr : Tendsto (fun n => |u n (σ n (q n)) - f (q n)|) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) halign.2
    exact le_ciSup_of_le (bddAbove_range_abs' (u n) f (σ n)) (q n) le_rfl
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq, sub_zero] using herr

private theorem exists_endpoint_approaches_subseq (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (_hB : ∀ n, 0 < B n) (e : LoopExcursion) (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (hsize : Tendsto (fun n => (τ n).size) atTop atTop)
    (u : ℕ → unitInterval) (i : (n : ℕ) → Fin (τ n).size) (s : unitInterval)
    (hu : Tendsto u atTop (𝓝 s))
    (hfloor : ∀ n, |(i n : ℤ) -
      (⌊((τ n).size : ℝ) * (σ n (u n) : ℝ)⌋₊ : ℤ)| ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : Bool,
      EndpointApproaches (fun n => τ (φ n)) (fun n => B (φ n)) e.1
        (fun n => σ (φ n)) (fun n => i (φ n)) s a := by
  let q := fun n => (σ n).symm (vertexTime (τ n) (i n))
  let D := fun n => ⨆ t : unitInterval, |((σ n).symm t : ℝ) - (t : ℝ)|
  let E := fun n => ⨆ t : unitInterval, |(σ n t : ℝ) - (t : ℝ)|
  have hE : Tendsto E atTop (𝓝 0) := halign.1
  have hD : Tendsto D atTop (𝓝 0) := by
    simpa only [D, TimeChange.iSup_abs_sub_symm] using halign.1
  have hNreal : Tendsto (fun n => ((τ n).size : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hsize
  have hsmall : Tendsto (fun n => 2 / ((τ n).size : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_inv_atTop_zero.comp hNreal)
  have hclock : Tendsto (fun n => |(q n : ℝ) - (u n : ℝ)|) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n => D n + 2 / ((τ n).size : ℝ) + E n) atTop (𝓝 0) := by
      simpa using (hD.add hsmall).add hE
    apply squeeze_zero (fun n => abs_nonneg _) (fun n => ?_) hlim
    calc
      |(q n : ℝ) - (u n : ℝ)| =
          |(((q n : ℝ) - (vertexTime (τ n) (i n) : ℝ)) +
            ((vertexTime (τ n) (i n) : ℝ) - (σ n (u n) : ℝ)) +
            ((σ n (u n) : ℝ) - (u n : ℝ)))| := by ring_nf
      _ ≤ |(q n : ℝ) - (vertexTime (τ n) (i n) : ℝ)| +
          |(vertexTime (τ n) (i n) : ℝ) - (σ n (u n) : ℝ)| +
          |(σ n (u n) : ℝ) - (u n : ℝ)| := by
        exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ D n + 2 / (τ n).size + E n := by
        apply add_le_add
        · apply add_le_add
          · apply le_ciSup_of_le
            refine ⟨1, ?_⟩
            · rintro x ⟨t, rfl⟩
              exact TimeChange.abs_sub_le (σ n).symm zero_le_one t
            exact le_rfl
          · exact vertexTime_floor_error_le (τ n) (i n) (σ n) (u n) (hfloor n)
        · apply le_ciSup_of_le
          refine ⟨1, ?_⟩
          · rintro x ⟨t, rfl⟩
            exact TimeChange.abs_sub_le (σ n) zero_le_one t
          exact le_rfl
  have hdiff : Tendsto (fun n => (q n : ℝ) - (u n : ℝ)) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq, sub_zero] using hclock
  have hqR : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (s : ℝ)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_subtype_rng.mp hu)
  have hq : Tendsto q atTop (𝓝 s) := tendsto_subtype_rng.mpr hqR
  have hend (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : Bool)
      (hv : Tendsto (fun n => e.1 (q (φ n))) atTop (𝓝 (endpointValue e.1 a s))) :
      EndpointApproaches (fun n => τ (φ n)) (fun n => B (φ n)) e.1
        (fun n => σ (φ n)) (fun n => i (φ n)) s a := by
    refine ⟨hq.comp hφ.tendsto_atTop, ?_⟩
    have ht := (aligned_moving_eval_sub (fun n => stepPath (τ n).increments (B n)) e.1 σ
      halign q).comp hφ.tendsto_atTop |>.add hv
    simpa only [Function.comp_def, sub_add_cancel, zero_add, q, (σ _).apply_symm_apply,
      stepPath_vertexTime'] using ht
  by_cases hf : ∃ᶠ n in atTop, s < q n
  · obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop hf
    refine ⟨φ, hφ, false, hend φ hφ false ?_⟩
    apply (isCadlag e.1).isRightContinuous s |>.tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr
      ⟨hq.comp hφ.tendsto_atTop, Eventually.of_forall hφq⟩
  by_cases heq : ∃ᶠ n in atTop, q n = s
  · obtain ⟨φ, hφ, hφq⟩ := extraction_of_frequently_atTop heq
    refine ⟨φ, hφ, false, hend φ hφ false ?_⟩
    simpa only [hφq, endpointValue, Bool.false_eq_true, ↓reduceIte] using
      (tendsto_const_nhds (x := e.1 s))
  rw [not_frequently] at hf heq
  have hleft : ∀ᶠ n in atTop, q n < s := by
    filter_upwards [hf, heq] with n hn hn'
    exact lt_of_le_of_ne (le_of_not_gt hn) hn'
  obtain ⟨φ, hφ, hφq⟩ := extraction_of_eventually_atTop hleft
  refine ⟨φ, hφ, true, hend φ hφ true ?_⟩
  apply (isCadlag e.1).tendsto_nhdsLT_leftLim s |>.comp
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hq.comp hφ.tendsto_atTop, Eventually.of_forall hφq⟩

private theorem coded_pair_dist_eq (e : LoopExcursion)
    (p q : CodedLooptree e) (s t : unitInterval)
    (hp : p = looptreeProjection e s) (hq : q = looptreeProjection e t) :
    dist p q = excursionLoopDist e.1 s t := by
  rw [hp, hq, dist_looptreeProjection]

private theorem scaled_pair_dist_eq (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (p q : ScaledMetric (reciprocalScale B hB) (LoopPrimePoint τ))
    (i j : Fin τ.size)
    (hp : p = ScaledMetric.toScaled (reciprocalScale B hB) ⟨τ.dfsEquiv i⟩)
    (hq : q = ScaledMetric.toScaled (reciprocalScale B hB) ⟨τ.dfsEquiv j⟩) :
    dist p q = dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ / B := by
  rw [hp, hq, ScaledMetric.dist_toScaled]
  change (1 / B) * _ = _ / B
  ring

private theorem abs_sub_tendsto_zero_same_limit {ι : Type*} {l : Filter ι}
    {u v : ι → ℝ} {a : ℝ} (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a)) :
    Tendsto (fun n => |u n - v n|) l (𝓝 0) := by
  simpa only [sub_self, abs_zero] using hu.sub hv |>.abs

private theorem exists_abs_sub_lt_of_tendsto_same_limit {ι : Type*} {l : Filter ι}
    [l.NeBot] {u v : ι → ℝ} {a ε : ℝ} (hu : Tendsto u l (𝓝 a))
    (hv : Tendsto v l (𝓝 a)) (hε : 0 < ε) : ∃ n, |u n - v n| < ε :=
  (abs_sub_tendsto_zero_same_limit hu hv).eventually (Iio_mem_nhds hε) |>.exists

private theorem coding_distortion_nonzero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (hne : ∃ t, e.1 t ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ codingCorrespondence (τ n) (B n) (hB n) e (σ n),
      ∀ q ∈ codingCorrespondence (τ n) (B n) (hB n) e (σ n),
        |dist p.1 q.1 - dist p.2 q.2| < ε := by
  have hsize := size_tendsto_atTop_of_nonzero τ B hB e hne hpath
  by_contra hn
  have hfreq := Filter.not_eventually.mp hn
  push Not at hfreq
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfreq
  choose p hp q hq hdist using hbad
  simp only [codingCorrespondence, Set.mem_ofPred_eq] at hp hq
  choose s i hp1 hp2 hi using hp
  choose t j hq1 hq2 hj using hq
  obtain ⟨s₀, ψ, hψ, hs⟩ := CompactSpace.tendsto_subseq (fun n => s n)
  obtain ⟨t₀, χ, hχ, ht⟩ := CompactSpace.tendsto_subseq (fun n => t (ψ n))
  let θ := fun n => ψ (χ n)
  have hθ : StrictMono θ := hψ.comp hχ
  have hθtop := hθ.tendsto_atTop
  have hθorig := hφ.tendsto_atTop.comp hθtop
  have hθalign : JumpAligned (fun n => stepPath (τ (φ (θ n))).increments (B (φ (θ n))))
      e.1 (fun n => σ (φ (θ n))) := ⟨halign.1.comp hθorig, halign.2.comp hθorig⟩
  have hsθ : Tendsto (fun n => s (θ n)) atTop (𝓝 s₀) := hs.comp hχ.tendsto_atTop
  obtain ⟨ρ, hρ, a, hiρ⟩ := exists_endpoint_approaches_subseq
    (fun n => τ (φ (θ n))) (fun n => B (φ (θ n))) (fun n => hB (φ (θ n))) e
    (fun n => σ (φ (θ n))) hθalign (hsize.comp hθorig) (fun n => s (θ n))
    (fun n => i (θ n)) s₀ hsθ (fun n => hi (θ n))
  have hρtop := hρ.tendsto_atTop
  have hρθtop := hθorig.comp hρtop
  have hθρalign : JumpAligned
      (fun n => stepPath (τ (φ (θ (ρ n)))).increments (B (φ (θ (ρ n))))) e.1
      (fun n => σ (φ (θ (ρ n)))) := ⟨halign.1.comp hρθtop, halign.2.comp hρθtop⟩
  have htθρ : Tendsto (fun n => t (θ (ρ n))) atTop (𝓝 t₀) :=
    ht.comp hρtop
  obtain ⟨ξ, hξ, b, hjξ⟩ := exists_endpoint_approaches_subseq
    (fun n => τ (φ (θ (ρ n)))) (fun n => B (φ (θ (ρ n))))
    (fun n => hB (φ (θ (ρ n)))) e (fun n => σ (φ (θ (ρ n)))) hθρalign (hsize.comp hρθtop)
    (fun n => t (θ (ρ n))) (fun n => j (θ (ρ n))) t₀ htθρ (fun n => hj (θ (ρ n)))
  let κ := fun n => θ (ρ (ξ n))
  have hκ : StrictMono κ := hθ.comp (hρ.comp hξ)
  have hκtop := hκ.tendsto_atTop
  have hκtop' := hφ.tendsto_atTop.comp hκtop
  let τκ := fun n => τ (φ (κ n))
  let Bκ := fun n => B (φ (κ n))
  let σκ := fun n => σ (φ (κ n))
  let hBκ := fun n => hB (φ (κ n))
  have hκalign : JumpAligned (fun n => stepPath (τκ n).increments (Bκ n))
      e.1 σκ := ⟨halign.1.comp hκtop', halign.2.comp hκtop'⟩
  have hiκ : EndpointApproaches τκ Bκ e.1
      σκ (fun n => i (κ n)) s₀ a :=
    ⟨hiρ.1.comp hξ.tendsto_atTop, hiρ.2.comp hξ.tendsto_atTop⟩
  have hκpath := hpath.comp hκtop'
  have hκheight := hheight.comp hκtop'
  have hm := moving_pair_dist_tendsto τκ Bκ
    hBκ e hex hκpath hκheight σκ hκalign
    (fun n => i (κ n)) (fun n => j (κ n)) s₀ t₀ a b hiκ hjξ
  have hsκ : Tendsto (fun n => s (κ n)) atTop (𝓝 s₀) :=
    (hsθ.comp hρtop).comp hξ.tendsto_atTop
  have htκ : Tendsto (fun n => t (κ n)) atTop (𝓝 t₀) := htθρ.comp hξ.tendsto_atTop
  have hcont : Tendsto (fun n => excursionLoopDist e.1 (s (κ n)) (t (κ n))) atTop
      (𝓝 (excursionLoopDist e.1 s₀ t₀)) :=
    (continuous_excursionLoopDist e.1 e.2).continuousAt.tendsto.comp (hsκ.prodMk_nhds htκ)
  have hu : Tendsto (fun n => dist (p (κ n)).1 (q (κ n)).1) atTop
      (𝓝 (excursionLoopDist e.1 s₀ t₀)) := by
    apply hcont.congr'
    filter_upwards [] with n
    exact coded_pair_dist_eq e (p (κ n)).1 (q (κ n)).1 (s (κ n)) (t (κ n))
      (hp1 (κ n)) (hq1 (κ n)) |>.symm
  have hv : Tendsto (fun n => dist (p (κ n)).2 (q (κ n)).2) atTop
      (𝓝 (excursionLoopDist e.1 s₀ t₀)) := by
    apply hm.congr'
    filter_upwards [] with n
    exact scaled_pair_dist_eq (τκ n) (Bκ n) (hBκ n) (p (κ n)).2 (q (κ n)).2
      (i (κ n)) (j (κ n)) (hp2 (κ n)) (hq2 (κ n)) |>.symm
  obtain ⟨n, hn⟩ := exists_abs_sub_lt_of_tendsto_same_limit hu hv hε
  exact (not_le_of_gt hn) (hdist (κ n))

private theorem sup_abs_stepPath_le (τ : PlaneTree) (B : ℝ) (t : unitInterval) :
    |stepPath τ.increments B t| ≤ ⨆ s : unitInterval, |stepPath τ.increments B s| := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range (stepPath τ.increments B))
  apply le_ciSup_of_le
  refine ⟨C, ?_⟩
  · rintro x ⟨s, rfl⟩
    have hz : stepPath τ.increments B 0 = 0 := by simp [stepPath]
    simpa only [Real.dist_eq, hz, sub_zero] using hC s 0
  exact le_rfl

private theorem sup_abs_stepPath_tendsto_zero_of_zero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (e : LoopExcursion) (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ)
    (he : ∀ t, e.1 t = 0) :
    Tendsto (fun n => ⨆ t : unitInterval, |stepPath (τ n).increments (B n) t|)
      atTop (𝓝 0) := by
  apply halign.2.congr'
  filter_upwards [] with n
  calc
    (⨆ t : unitInterval, |stepPath (τ n).increments (B n) (σ n t) - e.1 t|) =
        ⨆ t : unitInterval, |stepPath (τ n).increments (B n) (σ n t)| := by
      simp only [he, sub_zero]
    _ = ⨆ t : unitInterval, |stepPath (τ n).increments (B n) t| :=
      Equiv.iSup_comp (g := fun t : unitInterval => |stepPath (τ n).increments (B n) t|)
        (σ n).toEquiv

private theorem excursionLoopDist_eq_zero_of_zero (e : LoopExcursion)
    (he : ∀ t, e.1 t = 0) (s t : unitInterval) : excursionLoopDist e.1 s t = 0 := by
  have hleft (r : unitInterval) : Function.leftLim e.1 r = 0 := by
    apply le_antisymm _ (leftLim_nonneg_aux e.1 e.2 r)
    exact (e.2.2.2.2 r).trans_eq (he r)
  have hjump (r : unitInterval) : excursionJump e.1 r = 0 := by
    simp [excursionJump, he, hleft]
  have hraw (r u : unitInterval) : excursionTotalCoord e.1 r u = 0 := by
    have h := (excursionTotalCoord_spec e.1 e.2 r u).1
    rw [hjump r] at h
    exact le_antisymm h.2 h.1
  simp [excursionLoopDist, excursionLoopTerm, hraw, hjump, loopCircleDist]

private theorem loopPrime_dist_div_le (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (i j : Fin τ.size) :
    dist (⟨τ.dfsEquiv i⟩ : LoopPrimePoint τ) ⟨τ.dfsEquiv j⟩ / B ≤
      2 * ((τ.treeHeight : ℝ) / B) +
        2 * (⨆ t : unitInterval, |stepPath τ.increments B t|) := by
  rw [dist_loopPrime_eq_coordinate_sum τ B hB]
  have hnonneg (k l : Fin τ.size) : 0 ≤ discreteTotalCoord τ B k l :=
    div_nonneg (Nat.cast_nonneg _) hB.le
  calc
    (∑ k : Fin τ.size, loopCircleDist (((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B)
      (discreteTotalCoord τ B k i) (discreteTotalCoord τ B k j)) ≤
        ∑ k : Fin τ.size, (discreteTotalCoord τ B k i + discreteTotalCoord τ B k j) := by
      apply Finset.sum_le_sum
      intro k _
      calc
        loopCircleDist (((childCount τ (τ.dfsEquiv k).1 : ℝ) + 1) / B)
          (discreteTotalCoord τ B k i) (discreteTotalCoord τ B k j) ≤
            |discreteTotalCoord τ B k i - discreteTotalCoord τ B k j| := min_le_left _ _
        _ ≤ discreteTotalCoord τ B k i + discreteTotalCoord τ B k j := by
          rw [abs_le]
          constructor <;> linarith [hnonneg k i, hnonneg k j]
    _ = (∑ k : Fin τ.size, discreteTotalCoord τ B k i) +
        ∑ k : Fin τ.size, discreteTotalCoord τ B k j := Finset.sum_add_distrib
    _ = ((τ.height i : ℝ) / B + (τ.lukasiewicz i : ℝ) / B) +
        ((τ.height j : ℝ) / B + (τ.lukasiewicz j : ℝ) / B) := by
      rw [sum_discreteTotalCoord, sum_discreteTotalCoord]
    _ ≤ 2 * ((τ.treeHeight : ℝ) / B) +
        2 * (⨆ t : unitInterval, |stepPath τ.increments B t|) := by
      have hhi : τ.height i ≤ τ.treeHeight := Finset.le_sup (Finset.mem_univ i)
      have hhj : τ.height j ≤ τ.treeHeight := Finset.le_sup (Finset.mem_univ j)
      have hhiR : (τ.height i : ℝ) / B ≤ (τ.treeHeight : ℝ) / B :=
        (div_le_div_iff_of_pos_right hB).mpr (by exact_mod_cast hhi)
      have hhjR : (τ.height j : ℝ) / B ≤ (τ.treeHeight : ℝ) / B :=
        (div_le_div_iff_of_pos_right hB).mpr (by exact_mod_cast hhj)
      have hwi : (τ.lukasiewicz i : ℝ) / B ≤
          ⨆ t : unitInterval, |stepPath τ.increments B t| := by
        rw [← stepPath_vertexTime' τ B i]
        exact (le_abs_self _).trans (sup_abs_stepPath_le τ B (vertexTime τ i))
      have hwj : (τ.lukasiewicz j : ℝ) / B ≤
          ⨆ t : unitInterval, |stepPath τ.increments B t| := by
        rw [← stepPath_vertexTime' τ B j]
        exact (le_abs_self _).trans (sup_abs_stepPath_le τ B (vertexTime τ j))
      linarith

/-- Uniform distortion is DERIVED from C's three hypotheses;
[CurienKortchemski2014] l. 1068–1075,1119; blueprint §5(7). Quantifiers avoid an arbitrary supremum
or an assumed distortion predicate. -/
theorem codingCorrespondence_distortion_vanishes (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion) (hex : ExcursionExhaustion e.1)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (σ : ℕ → TimeChange 1)
    (halign : JumpAligned (fun n => stepPath (τ n).increments (B n)) e.1 σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ p ∈ codingCorrespondence (τ n) (B n) (hB n) e (σ n),
      ∀ q ∈ codingCorrespondence (τ n) (B n) (hB n) e (σ n),
        |dist p.1 q.1 - dist p.2 q.2| < ε := by
  intro ε hε
  by_cases hne : ∃ t, e.1 t ≠ 0
  · exact coding_distortion_nonzero τ B hB e hex hpath hheight σ halign hne ε hε
  · push Not at hne
    have hsup := sup_abs_stepPath_tendsto_zero_of_zero τ B e σ halign hne
    have hlim : Tendsto (fun n => 2 * (((τ n).treeHeight : ℝ) / B n) +
        2 * (⨆ t : unitInterval, |stepPath (τ n).increments (B n) t|)) atTop (𝓝 0) := by
      simpa using (hheight.const_mul 2).add (hsup.const_mul 2)
    filter_upwards [hlim.eventually (Iio_mem_nhds hε)] with n hn p hp q hq
    rcases hp with ⟨s, i, hp1, hp2, -⟩
    rcases hq with ⟨t, j, hq1, hq2, -⟩
    have hc := coded_pair_dist_eq e p.1 q.1 s t hp1 hq1
    have hd := scaled_pair_dist_eq (τ n) (B n) (hB n) p.2 q.2 i j hp2 hq2
    rw [hc, excursionLoopDist_eq_zero_of_zero e hne, hd, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg dist_nonneg (hB n).le)]
    exact (loopPrime_dist_div_le (τ n) (B n) (hB n) i j).trans_lt hn

private theorem ghDist_le_two_of_correspondence (τ : PlaneTree) (B : ℝ) (hB : 0 < B)
    (e : LoopExcursion) (σ : TimeChange 1) {δ : ℝ}
    (hdis : ∀ p ∈ codingCorrespondence τ B hB e σ,
      ∀ q ∈ codingCorrespondence τ B hB e σ, |dist p.1 q.1 - dist p.2 q.2| < δ) :
    ghDist (ScaledMetric (reciprocalScale B hB) (LoopPrimePoint τ)) (CodedLooptree e) ≤
      2 * δ := by
  rw [ghDist, dist_comm]
  let Φ : ↥(Set.univ : Set (CodedLooptree e)) →
      ScaledMetric (reciprocalScale B hB) (LoopPrimePoint τ) := fun x =>
    Classical.choose ((codingCorrespondence_surjective τ B hB e σ).1 x.1)
  have hΦ (x : ↥(Set.univ : Set (CodedLooptree e))) :
      (x.1, Φ x) ∈ codingCorrespondence τ B hB e σ :=
    Classical.choose_spec ((codingCorrespondence_surjective τ B hB e σ).1 x.1)
  have happrox : ghDist (CodedLooptree e)
      (ScaledMetric (reciprocalScale B hB) (LoopPrimePoint τ)) ≤ 2 * δ := by
    have h := GromovHausdorff.ghDist_le_of_approx_subsets Φ (ε₁ := 0) (ε₂ := 2 * δ)
      (ε₃ := δ) (fun x => ⟨x, Set.mem_univ _, by simp⟩) (fun y => ?_) (fun x y => ?_)
    · convert h using 1
      ring
    · obtain ⟨x, hx⟩ := (codingCorrespondence_surjective τ B hB e σ).2 y
      let z : ↥(Set.univ : Set (CodedLooptree e)) := ⟨x, Set.mem_univ _⟩
      refine ⟨z, ?_⟩
      have hz := hdis (x, y) hx (x, Φ z) (hΦ z)
      simpa [z, dist_self] using hz.le
    · change |dist x.1 y.1 - dist (Φ x) (Φ y)| ≤ 2 * δ
      have hh := (hdis (x.1, Φ x) (hΦ x) (y.1, Φ y) (hΦ y)).le
      exact hh.trans (by linarith [abs_nonneg (dist x.1 y.1 - dist (Φ x) (Φ y))])
  exact happrox

/-- Bundled deterministic GH theorem: precisely J1 convergence,
height negligibility, and exhaustion. Excursion properties live in e, and B→∞
is derived. [CurienKortchemski2014] thm:continuity l. 993–1000, proof l. 1033–1119. -/
theorem ghDist_loopPrime_tendsto_zero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (hex : ExcursionExhaustion e.1) :
    Tendsto (fun n => ghDist
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
      (CodedLooptree e)) atTop (𝓝 0) := by
  obtain ⟨σ, halign⟩ := exists_jumpAligned hpath
  refine Metric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  filter_upwards [codingCorrespondence_distortion_vanishes τ B hB e hex hpath hheight σ
    halign (ε / 3) (by positivity)] with n hn
  have h := ghDist_le_two_of_correspondence (τ n) (B n) (hB n) e (σ n) hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ ghDist
    (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
    (CodedLooptree e) from dist_nonneg)]
  exact h.trans_lt (by linarith)

/-- The same C conclusion in GHSpace, not a totalized junk map;
[CurienKortchemski2014] l. 1041. -/
theorem toGHSpace_loopPrime_tendsto (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (hex : ExcursionExhaustion e.1) :
    Tendsto (fun n => toGHSpace
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))) atTop
      (𝓝 (toGHSpace (CodedLooptree e))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact ghDist_loopPrime_tendsto_zero τ B hB e hpath hheight hex

/-- Raw-limit corollary derives the excursion bundle from J1 and (E).
No assumption of no-negative-jumps is smuggled into this corollary;
[CurienKortchemski2014] l. 1033–1119. -/
theorem ghDist_loopPrime_tendsto_zero_raw (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (f : D 1 ℝ)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 f))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (hex : ExcursionExhaustion f) :
    let e : LoopExcursion :=
      ⟨f, isLoopExcursion_of_stepPath_limit_exhaustion τ B hB f hpath hex⟩
    Tendsto (fun n => ghDist
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
      (CodedLooptree e)) atTop (𝓝 0) := by
  exact ghDist_loopPrime_tendsto_zero τ B hB
    ⟨f, isLoopExcursion_of_stepPath_limit_exhaustion τ B hB f hpath hex⟩
    hpath hheight hex

/-- The proved comparison tends to zero at the derived scale;
[CurienKortchemski2014] l. 1040–1044. Uses ghDist_loopPrime_loop_le ≤1/B, stronger than source ≤2/B.
-/
theorem ghDist_loopPrime_loop_tendsto_zero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1)) :
    Tendsto (fun n => ghDist
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n))))
      atTop (𝓝 0) := by
  have hBtop := norming_tendsto_atTop τ B hB e hpath
  have hinv : Tendsto (fun n => 1 / B n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hinv
  change ghDist (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
    (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n))) ≤ 1 / B n
  simpa only [reciprocalScale] using
    ghDist_loopPrime_loop_le (τ n) (reciprocalScale (B n) (hB n))

/-- C for the source's Loop convention, transferred through slice A;
[CurienKortchemski2014] l. 993–1000,1040–1044. Same three hypotheses, no supplier premise. -/
theorem ghDist_loop_tendsto_zero (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (hex : ExcursionExhaustion e.1) :
    Tendsto (fun n => ghDist
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n)))
      (CodedLooptree e)) atTop (𝓝 0) := by
  have hp := ghDist_loopPrime_tendsto_zero τ B hB e hpath hheight hex
  have hc := ghDist_loopPrime_loop_tendsto_zero τ B hB e hpath
  have hsum := hc.add hp
  apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) (by simpa using hsum)
  change dist (toGHSpace _) (toGHSpace _) ≤ _
  calc
    dist (toGHSpace (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n))))
        (toGHSpace (CodedLooptree e)) ≤
      dist (toGHSpace (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n))))
        (toGHSpace (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))) +
      dist (toGHSpace (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n))))
        (toGHSpace (CodedLooptree e)) := dist_triangle _ _ _
    _ = ghDist (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n)))
        (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n))) +
        ghDist (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
          (CodedLooptree e) := rfl
    _ = ghDist (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
        (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n))) +
        ghDist (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPrimePoint (τ n)))
          (CodedLooptree e) := by
      congr 1
      exact dist_comm _ _

/-- Source Loop conclusion in GHSpace; [CurienKortchemski2014] l. 999–1000. -/
theorem toGHSpace_loop_tendsto (τ : ℕ → PlaneTree) (B : ℕ → ℝ)
    (hB : ∀ n, 0 < B n) (e : LoopExcursion)
    (hpath : Tendsto (fun n => stepPath (τ n).increments (B n)) atTop (𝓝 e.1))
    (hheight : Tendsto (fun n => ((τ n).treeHeight : ℝ) / B n) atTop (𝓝 0))
    (hex : ExcursionExhaustion e.1) :
    Tendsto (fun n => toGHSpace
      (ScaledMetric (reciprocalScale (B n) (hB n)) (LoopPoint (τ n)))) atTop
      (𝓝 (toGHSpace (CodedLooptree e))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact ghDist_loop_tendsto_zero τ B hB e hpath hheight hex

end BGW.Looptrees
