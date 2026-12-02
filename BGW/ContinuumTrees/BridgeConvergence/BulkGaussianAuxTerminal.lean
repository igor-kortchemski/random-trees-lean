/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLT
public import BGW.ContinuumTrees.BridgeConvergence.BulkGaussianAuxDensity

import Mathlib.Data.Fin.Rev

/-!
# Terminal windows of moving bridges

Reversing the increments of a moving bridge preserves its law and turns a terminal window into an
initial one, up to the deterministic endpoint drift `m_n/(n B_n)`. On a fixed strict prefix the
bridge law has a bounded density with respect to the unconditioned walk, whose initial windows are
controlled by Doob's maximal inequality and the uniform convergence of its deterministic drift.

## Main statement

* `movingBridge_terminalWindow_of_bound`: eventual terminal-window control of the moving bridge,
  given an eventual bound of the prefix density on one strict prefix.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace BGW.Probability.BridgeConvergence

open BGW.Skorokhod BGW.Probability.RealWalk

/-! ### Initial windows -/

/-- The open event that a path exceeds `r` in absolute value somewhere in `[0,c]`. -/
private def initialExceed {T : ℝ} (c r : ℝ) : Set (D T ℝ) :=
  {x | ∃ t : Set.Icc (0 : ℝ) T, (t : ℝ) ≤ c ∧ r < |x t|}

/-- Initial window exceedances are measurable, by a countable detecting family of times. -/
private theorem measurableSet_initialExceed {T c r : ℝ} (hc0 : 0 ≤ c) (hcT : c ≤ T) :
    MeasurableSet (initialExceed (T := T) c r) := by
  let J : Set (Set.Icc (0 : ℝ) T) := Iic ⟨c, hc0, hcT⟩
  have hJ : J.OrdConnected := ordConnected_Iic
  obtain ⟨K, hKc, hK⟩ := exists_countable_detecting_times hJ
  let KT := {q : J // q ∈ K}
  let _ : Countable KT := hKc.to_subtype
  have heq : initialExceed (T := T) c r = ⋃ q : KT, {x | r < |x q.val.val|} := by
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

private theorem initialExceed_mono {T c c' r : ℝ} (hcc' : c ≤ c') :
    initialExceed (T := T) c r ⊆ initialExceed c' r := by
  rintro x ⟨t, ht, hx⟩
  exact ⟨t, ht.trans hcc', hx⟩

/-- Value of the moving path. -/
private theorem movingWalkPath_apply (m : ℕ) (B : ℝ) (n : ℕ) (ω : ℕ → ℕ)
    (t : Set.Icc (0 : ℝ) 1) :
    movingWalkPath m B n ω t =
      partialSum (fun i => (ω i : ℝ)) ⌊(n : ℝ) * (t : ℝ)⌋₊ / B - (m : ℝ) / B * (t : ℝ) := rfl

/-! ### Reversal of bridge increments -/

/-- Reverse the order of a finite increment vector. -/
private def revVec {n : ℕ} (p : Fin n → ℕ) : Fin n → ℕ := fun i => p i.rev

private theorem measurable_revVec (n : ℕ) : Measurable (revVec (n := n)) :=
  measurable_of_countable _

/-- Reversal preserves a finite iid product law. -/
private theorem map_revVec_pi (ρ : Measure ℕ) [SigmaFinite ρ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => ρ).map revVec = Measure.pi fun _ : Fin n => ρ := by
  have hp := Measure.pi_map_piCongrLeft (Fin.revPerm (n := n)) (fun _ : Fin n => ρ)
  have hf : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) Fin.revPerm) = revVec := by
    funext ω i
    have hh := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℕ)
      Fin.revPerm ω i.rev
    simpa [revVec] using hh
  rw [hf] at hp
  exact hp

/-- Reversal preserves the law of iid increments conditioned on their sum. -/
private theorem map_revVec_conditionedIidMeasure (v : ℕ → ℝ≥0)
    (hv0 : WeightedBridge.stepTotalMass v ≠ 0) (hvtop : WeightedBridge.stepTotalMass v ≠ ⊤)
    (n m : ℕ) :
    (WeightedBridge.conditionedIidMeasure v hv0 hvtop n m).map revVec =
      WeightedBridge.conditionedIidMeasure v hv0 hvtop n m := by
  unfold WeightedBridge.conditionedIidMeasure
  set P := WeightedBridge.iidStepMeasure v hv0 hvtop n
  set S := WeightedBridge.sumEvent n m
  have hP : P.map revVec = P := map_revVec_pi _ n
  have hS : revVec ⁻¹' S = S := by
    ext p
    change ∑ i : Fin n, p (Fin.rev i) = m ↔ ∑ i : Fin n, p i = m
    rw [Fintype.sum_equiv (Fin.revPerm (n := n)) (fun i => p (Fin.rev i)) p (fun _ => rfl)]
  have hm : (P[|revVec ⁻¹' S]).map revVec = (P.map revVec)[|S] := by
    ext A hA
    rw [Measure.map_apply (measurable_revVec n) hA,
      cond_apply' ((measurable_revVec n) hA), cond_apply' hA,
      Measure.map_apply (measurable_revVec n) (Set.to_countable _).measurableSet,
      Measure.map_apply (measurable_revVec n) ((Set.to_countable _).measurableSet.inter hA),
      preimage_inter]
  simpa only [hS, hP] using hm

private theorem extendIncrements_revVec {n : ℕ} (p : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    extendIncrements (revVec p) i = extendIncrements p (n - 1 - i) := by
  have hi' : n - 1 - i < n := by omega
  simp only [extendIncrements, hi, hi', ↓reduceDIte, revVec]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

private theorem sum_range_extendIncrements {n : ℕ} (p : Fin n → ℕ) :
    ∑ i ∈ Finset.range n, (extendIncrements p i : ℝ) = ∑ i, (p i : ℝ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => (extendIncrements p i : ℝ)) n]
  apply Finset.sum_congr rfl
  intro i _
  simp [extendIncrements, i.isLt]

/-- Reversed prefix sums are the total minus the complementary original prefix. -/
private theorem partialSum_revVec {n K : ℕ} (hK : K ≤ n) (p : Fin n → ℕ) :
    partialSum (fun i => (extendIncrements (revVec p) i : ℝ)) (n - K) =
      ∑ i, (p i : ℝ) - partialSum (fun i => (extendIncrements p i : ℝ)) K := by
  unfold partialSum
  set f : ℕ → ℝ := fun i => (extendIncrements p i : ℝ) with hf
  have h1 : ∑ i ∈ Finset.range (n - K), (extendIncrements (revVec p) i : ℝ) =
      ∑ i ∈ Finset.range (n - K), f (K + (n - K - 1 - i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [extendIncrements_revVec p (by omega), hf]
    dsimp only
    rw [show K + (n - K - 1 - i) = n - 1 - i by omega]
  have h2 := Finset.sum_range_reflect (fun j => f (K + j)) (n - K)
  have h3 := Finset.sum_range_add f K (n - K)
  rw [Nat.add_sub_cancel' hK] at h3
  rw [h1, h2, ← sum_range_extendIncrements p]
  linarith

/-- **Pathwise reversal.** A terminal exceedance of a bridge path gives an initial exceedance of the
reversed bridge path, up to the endpoint drift error `m/(nB)`. -/
private theorem reversed_mem_initialExceed {m n : ℕ} {B ε δ : ℝ} (hn : 1 ≤ n) (hB : 0 < B)
    (hnδ : 1 ≤ δ * n) (hm : (m : ℝ) / (n * B) ≤ ε / 2)
    {p : Fin n → ℕ} (hp : ∑ i, p i = m)
    (hx : movingWalkPath m B n (extendIncrements p) ∈ windowExceed (1 - δ) ε) :
    movingWalkPath m B n (extendIncrements (revVec p)) ∈ initialExceed (2 * δ) (ε / 2) := by
  obtain ⟨t, ht, hxt⟩ := hx
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set K := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hK
  have hKle : (K : ℝ) ≤ n * t := Nat.floor_le (mul_nonneg hnR.le t.2.1)
  have hKgt : (n : ℝ) * t < K + 1 := Nat.lt_floor_add_one _
  have hKn : K ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_right hnR.le t.2.2)
  have hj : ((n - K : ℕ) : ℝ) = n - K := Nat.cast_sub hKn
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hjle : ((n - K : ℕ) : ℝ) ≤ 2 * δ * n := by
    rw [hj]
    nlinarith
  let s : Set.Icc (0 : ℝ) 1 := ⟨((n - K : ℕ) : ℝ) / n, div_nonneg (Nat.cast_nonneg _) hnR.le,
    (div_le_one hnR).mpr (by rw [hj]; linarith)⟩
  have hsidx : ⌊(n : ℝ) * (s : ℝ)⌋₊ = n - K := by
    change ⌊(n : ℝ) * (((n - K : ℕ) : ℝ) / n)⌋₊ = n - K
    rw [mul_div_cancel₀ _ hnR.ne', Nat.floor_natCast]
  have hsum : (∑ i, (p i : ℝ)) = m := by exact_mod_cast hp
  have hvals : movingWalkPath m B n (extendIncrements p) t +
      movingWalkPath m B n (extendIncrements (revVec p)) s =
        (m : ℝ) / B * (((K : ℝ) - n * t) / n) := by
    rw [movingWalkPath_apply, movingWalkPath_apply, hsidx, ← hK, partialSum_revVec hKn, hsum]
    change _ + (_ - (m : ℝ) / B * (((n - K : ℕ) : ℝ) / n)) = _
    rw [hj]
    field_simp
    ring
  have hbound : |(m : ℝ) / B * (((K : ℝ) - n * t) / n)| ≤ (m : ℝ) / (n * B) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hB.le), abs_div,
      abs_of_pos hnR]
    have h1 : |(K : ℝ) - n * t| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc
      (m : ℝ) / B * (|(K : ℝ) - n * t| / n) ≤ (m : ℝ) / B * (1 / n) := by
        gcongr
      _ = (m : ℝ) / (n * B) := by field_simp
  refine ⟨s, ?_, ?_⟩
  · change ((n - K : ℕ) : ℝ) / n ≤ 2 * δ
    rw [div_le_iff₀ hnR]
    linarith
  · rw [abs_le] at hbound
    rw [lt_abs] at hxt ⊢
    rcases hxt with h | h
    · right
      linarith
    · left
      linarith

/-- **Terminal-to-initial reduction for moving bridges.** -/
private theorem movingBridgeLaw_windowExceed_le_initial (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (B : ℕ → ℝ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {n : ℕ} (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    {ε δ : ℝ} (hn : 1 ≤ n) (hB : 0 < B n) (hδ : 0 < δ) (hδ1 : 2 * δ ≤ 1)
    (hnδ : 1 ≤ δ * n) (hm : (m n : ℝ) / (n * B n) ≤ ε / 2) :
    (movingBridgeLaw μ m B n hpos : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) ≤
      (movingBridgeLaw μ m B n hpos : Measure (D 1 ℝ)) (initialExceed (2 * δ) (ε / 2)) := by
  rw [movingBridgeLaw_eq_conditionedIid μ θ m B hθsum n hpos]
  set ν := WeightedBridge.conditionedIidMeasure (exponentialWeights μ (θ n))
    (exponentialWeights_totalMass_ne_zero μ (θ n) (hθsum n))
    (exponentialWeights_totalMass_ne_top μ (θ n) (hθsum n)) n (m n) with hν
  set f : (Fin n → ℕ) → D 1 ℝ := fun p => movingWalkPath (m n) (B n) n (extendIncrements p)
  have hf : Measurable f := measurable_of_countable f
  have hW := measurableSet_windowExceed (T := 1) (c := 1 - δ) (r := ε) (by linarith)
    (by linarith)
  have hE := measurableSet_initialExceed (T := 1) (c := 2 * δ) (r := ε / 2) (by linarith) hδ1
  rw [Measure.map_apply hf hW, Measure.map_apply hf hE]
  have hrev : ν.map revVec = ν := map_revVec_conditionedIidMeasure _ _ _ n (m n)
  calc
    ν (f ⁻¹' windowExceed (1 - δ) ε) ≤
        ν (revVec ⁻¹' (f ⁻¹' initialExceed (2 * δ) (ε / 2))) := by
      apply measure_mono_ae
      rw [hν, WeightedBridge.conditionedIidMeasure]
      exact ae_cond_of_forall_mem (Set.to_countable _).measurableSet
        fun p hp hx => reversed_mem_initialExceed hn hB hnδ hm hp hx
    _ = (ν.map revVec) (f ⁻¹' initialExceed (2 * δ) (ε / 2)) :=
      (Measure.map_apply (measurable_revVec n) (hf hE)).symm
    _ = ν (f ⁻¹' initialExceed (2 * δ) (ε / 2)) := by rw [hrev]

/-! ### Density transfer on a strict prefix -/

/-- On an initial window inside a strict prefix, the bridge probability is at most the density
bound times the unconditioned probability. -/
private theorem movingBridgeLaw_initialExceed_le_of_ne_zero (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (B : ℕ → ℝ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) {n : ℕ}
    (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) (hB : B n ≠ 0) {C : ℝ}
    (hC : ∀ x, movingPrefixDensity (movingStepLaw μ θ hθsum) m B n a x ≤ C)
    {c r : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) :
    (movingBridgeLaw μ m B n hpos : Measure (D 1 ℝ)) (initialExceed c r) ≤
      ENNReal.ofReal C * (movingWalkLaw (movingStepLaw μ θ hθsum) m B n :
        Measure (D 1 ℝ)) (initialExceed c r) := by
  have ha1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha.2.le
  have hEa := measurableSet_initialExceed (T := (a : ℝ)) (r := r) hc0 hca
  have hpre : BGW.Skorokhod.restrict (E := ℝ) ha1 ⁻¹' initialExceed (T := (a : ℝ)) c r =
      initialExceed (T := 1) c r := by
    ext x
    constructor
    · rintro ⟨t, ht, hx⟩
      exact ⟨⟨t, t.2.1, t.2.2.trans ha1⟩, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨⟨t, t.2.1, ht.trans hca⟩, ht, hx⟩
  have hprefix (P : ProbabilityMeasure (D 1 ℝ)) :
      (P : Measure (D 1 ℝ)) (initialExceed c r) =
        (prefixLaw P a ha.2.le : Measure (D (a : ℝ) ℝ)) (initialExceed c r) := by
    change _ = Measure.map (BGW.Skorokhod.restrict (E := ℝ) ha1) (P : Measure (D 1 ℝ)) _
    rw [Measure.map_apply (measurable_restrict _) hEa, hpre]
  rw [hprefix, hprefix,
    movingBridgeLaw_prefix_withDensity_of_ne_zero μ θ m hθsum B ha n hpos hB,
    withDensity_apply _ hEa]
  calc
    ∫⁻ x in initialExceed c r, ENNReal.ofReal
        (movingPrefixDensity (movingStepLaw μ θ hθsum) m B n a x)
          ∂(prefixLaw (movingWalkLaw (movingStepLaw μ θ hθsum) m B n) a ha.2.le :
            Measure (D (a : ℝ) ℝ)) ≤
        ∫⁻ _ in initialExceed c r, ENNReal.ofReal C
          ∂(prefixLaw (movingWalkLaw (movingStepLaw μ θ hθsum) m B n) a ha.2.le :
            Measure (D (a : ℝ) ℝ)) :=
      lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hC x)
    _ = _ := setLIntegral_const _ _

private theorem movingBridgeLaw_initialExceed_le (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ : ℝ} (hσ : 0 < σ) {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1) {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < WeightedBridge.normalizer (stepWeights μ) n (m n)) {C : ℝ}
    (hC : ∀ x, movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a x ≤ C)
    {c r : ℝ} (hc0 : 0 ≤ c) (hca : c ≤ a) :
    (movingBridgeLaw μ m (bulkNorm σ) n hpos : Measure (D 1 ℝ)) (initialExceed c r) ≤
      ENNReal.ofReal C * (movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n :
        Measure (D 1 ℝ)) (initialExceed c r) := by
  have hB : bulkNorm σ n ≠ 0 := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  exact movingBridgeLaw_initialExceed_le_of_ne_zero μ θ m hθsum (bulkNorm σ) ha hpos hB hC hc0
    hca

/-! ### Initial windows of the unconditioned moving walk -/

private theorem measurable_movingWalkPath' (m : ℕ) (B : ℝ) (n : ℕ) :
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
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (ω i : ℝ)) / B - (m / B) * (t : ℝ))
    fun_prop
  exact heval.comap_le

/-- The tilted iid law, centered coordinatewise, is the iid law of the centered real row. -/
private theorem map_natIidLaw_center' (ν : PMF ℕ) :
    Measure.map (fun ω : ℕ → ℕ => fun i => (ω i : ℝ) - stepMean ν)
        (natIidLaw ν : Measure (ℕ → ℕ)) =
      (iidLaw (centeredRealLaw ν) : Measure (ℕ → ℝ)) := by
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ => ν.toMeasure)
    (f := fun _ (k : ℕ) => (k : ℝ) - stepMean ν) (fun _ => measurable_of_countable _)

/-- **Initial windows of the unconditioned moving walk.** For a sufficiently short initial window,
the moving walk eventually exceeds a fixed level there with arbitrarily small probability. -/
private theorem exists_movingWalkLaw_initialExceed_le (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ᶠ n in atTop,
      (movingWalkLaw (movingStepLaw μ θ hθsum) m (bulkNorm σ) n : Measure (D 1 ℝ))
        (initialExceed c r) ≤ ENNReal.ofReal q := by
  set ν := movingStepLaw μ θ hθsum with hν
  obtain ⟨ρ, M, C, _hM, hC, _h3, h2, _hvar', hρ⟩ :=
    exists_centered_tilted_rows μ θ hμexp hθ hθsum hvar
  obtain ⟨α, hα, N, hN⟩ := small_block_max hC hσ h2 (e := r / 2) (q := q) (by positivity) hq
  have hdrift := movingDrift_uniform hσ (fun n => stepMean_nonneg (ν n))
    (tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum) hend (r / 4) (by positivity)
  set κ := |lambda / σ| with hκ
  have hκ0 : 0 ≤ κ := abs_nonneg _
  set c := min (min α (r / (4 * (κ + 1)))) (1 / 2) with hc_def
  have hc : 0 < c := lt_min (lt_min hα (by positivity)) (by norm_num)
  have hcα : c ≤ α := (min_le_left _ _).trans (min_le_left _ _)
  have hcκ : c ≤ r / (4 * (κ + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hκc : κ * c ≤ r / 4 := by
    calc
      κ * c ≤ κ * (r / (4 * (κ + 1))) := mul_le_mul_of_nonneg_left hcκ hκ0
      _ = r / 4 * (κ / (κ + 1)) := by field_simp
      _ ≤ r / 4 := mul_le_of_le_one_right (by positivity)
        ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨c, hc, hc2, ?_⟩
  filter_upwards [hρ, hdrift, eventually_ge_atTop (max N 1)] with n hρn hdn hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
  have hBpos : 0 < bulkNorm σ n := by
    rw [bulkNorm_eq_mul_sqrt hσ]
    positivity
  let ctr : (ℕ → ℕ) → ℕ → ℝ := fun ω i => (ω i : ℝ) - stepMean (ν n)
  have hctr : Measurable ctr := Measurable.of_eval fun i =>
    (measurable_of_countable (fun k : ℕ => (k : ℝ) - stepMean (ν n))).comp
      (measurable_pi_apply i)
  set M' := maxExceed ⌊c * n⌋₊ (r / 2 * (σ * Real.sqrt n)) with hM'
  have hsub : movingWalkPath (m n) (bulkNorm σ n) n ⁻¹' initialExceed c r ⊆ ctr ⁻¹' M' := by
    rintro ω ⟨t, htc, hxt⟩
    set K := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hK
    refine ⟨K, ?_, ?_⟩
    · apply Nat.floor_mono
      nlinarith [t.2.1]
    · have hdt := hdn t
      have hdrift_eq : movingDrift (m n) (bulkNorm σ n) n (stepMean (ν n)) t =
          (K : ℝ) * stepMean (ν n) / bulkNorm σ n - (m n : ℝ) / bulkNorm σ n * t := by
        change partialSum (fun _ => stepMean (ν n)) K / bulkNorm σ n -
          (m n : ℝ) / bulkNorm σ n * t = _
        simp [partialSum]
      have hlin : linearPath (-(lambda / σ)) t = -(lambda / σ) * t := rfl
      rw [hdrift_eq, hlin] at hdt
      set Dn := (K : ℝ) * stepMean (ν n) / bulkNorm σ n - (m n : ℝ) / bulkNorm σ n * t
        with hDn
      have hpath : movingWalkPath (m n) (bulkNorm σ n) n ω t =
          partialSum (ctr ω) K / bulkNorm σ n + Dn := by
        rw [movingWalkPath_apply, ← hK, hDn]
        simp only [ctr, partialSum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        ring
      have hD : |Dn| ≤ r / 2 := by
        have hκt : |-(lambda / σ) * (t : ℝ)| ≤ r / 4 := by
          rw [abs_mul, abs_neg, abs_of_nonneg t.2.1, ← hκ]
          exact (mul_le_mul_of_nonneg_left htc hκ0).trans hκc
        calc
          |Dn| = |(Dn - -(lambda / σ) * t) + (-(lambda / σ) * t)| := by
            congr 1
            ring
          _ ≤ |Dn - -(lambda / σ) * t| + |-(lambda / σ) * t| := abs_add_le _ _
          _ ≤ r / 4 + r / 4 := add_le_add hdt hκt
          _ = r / 2 := by ring
      rw [hpath] at hxt
      have hS : r / 2 < |partialSum (ctr ω) K| / bulkNorm σ n := by
        have h := abs_add_le (partialSum (ctr ω) K / bulkNorm σ n) Dn
        rw [abs_div, abs_of_pos hBpos] at h
        linarith
      rw [lt_div_iff₀ hBpos, bulkNorm_eq_mul_sqrt hσ] at hS
      exact hS
  have hE := measurableSet_initialExceed (T := 1) (r := r) hc.le (by linarith)
  have hfloor : ((⌊c * n⌋₊ : ℕ) : ℝ) ≤ α * n + 2 := by
    have h := Nat.floor_le (mul_nonneg hc.le hnR.le)
    nlinarith
  have htail := hN n hnN ⌊c * n⌋₊ hfloor
  rw [hρn] at htail
  calc
    (movingWalkLaw ν m (bulkNorm σ) n : Measure (D 1 ℝ)) (initialExceed c r) =
        (natIidLaw (ν n) : Measure (ℕ → ℕ))
          (movingWalkPath (m n) (bulkNorm σ n) n ⁻¹' initialExceed c r) :=
      Measure.map_apply (measurable_movingWalkPath' _ _ _) hE
    _ ≤ (natIidLaw (ν n) : Measure (ℕ → ℕ)) (ctr ⁻¹' M') := measure_mono hsub
    _ = Measure.map ctr (natIidLaw (ν n) : Measure (ℕ → ℕ)) M' :=
      (Measure.map_apply hctr (measurableSet_maxExceed _ _)).symm
    _ = (iidLaw (centeredRealLaw (ν n)) : Measure (ℕ → ℝ)) M' := by
      rw [map_natIidLaw_center']
    _ = ENNReal.ofReal (maxTail (centeredRealLaw (ν n)) ⌊c * n⌋₊
          (r / 2 * (σ * Real.sqrt n))) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal htail

/-! ### Assembly -/

/-- The endpoint drift error `m_n/(n B_n)` of the reversal vanishes. -/
private theorem tendsto_endpoint_drift {ν : ℕ → PMF ℕ} {m : ℕ → ℕ} {σ lambda L : ℝ}
    (hσ : 0 < σ) (hmean : Tendsto (fun n => stepMean (ν n)) atTop (𝓝 L))
    (hend : Tendsto (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (ν n)) / Real.sqrt (n : ℝ))
      atTop (𝓝 lambda)) :
    Tendsto (fun n : ℕ => (m n : ℝ) / (n * bulkNorm σ n)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinvn : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h := ((hend.mul hinvn).add (hmean.mul hinv)).div_const σ
  simp only [mul_zero, add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hnR.le).symm
  rw [bulkNorm_eq_mul_sqrt hσ]
  field_simp
  rw [hnsq]
  ring

/-- **Moving-bridge terminal windows from initial-window and prefix-density controls.** Given an
unconditioned initial-window estimate, eventually positive norming, vanishing reversal drift, and an
eventually bounded endpoint-density ratio on one strict prefix, the moving bridge has eventually
small terminal windows. -/
theorem movingBridge_terminalWindow_of_initial_bound (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    (B : ℕ → ℝ) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hdrift : Tendsto (fun n : ℕ => (m n : ℝ) / (n * B n)) atTop (𝓝 0))
    (hinitial : ∀ {r q : ℝ}, 0 < r → 0 < q →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
        (movingWalkLaw (movingStepLaw μ θ hθsum) m B n : Measure (D 1 ℝ))
          {x | ∃ t : Set.Icc (0 : ℝ) 1, (t : ℝ) ≤ c ∧ r < |x t|} ≤ ENNReal.ofReal q)
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      movingPrefixDensity (movingStepLaw μ θ hθsum) m B n a x ≤ C)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw μ m B n (hpos n) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  obtain ⟨C, hC⟩ := hbound
  set C' := max C 0 + 1 with hC'_def
  have hC' : 0 < C' := by positivity
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
  have ha1 : (a : ℝ) < 1 := by exact_mod_cast ha.2
  obtain ⟨c, hc, hU⟩ := hinitial (r := ε / 2) (q := η / (2 * C'))
    (half_pos hε) (by positivity)
  set c' := min c (a : ℝ) with hc'_def
  have hc' : 0 < c' := lt_min hc ha0
  set δ := c' / 2 with hδ_def
  have hδ : 0 < δ := half_pos hc'
  have h2δ : 2 * δ = c' := by rw [hδ_def]; ring
  have hc'a : c' ≤ a := min_le_right _ _
  have hδ1 : 2 * δ ≤ 1 := by rw [h2δ]; linarith
  refine ⟨δ, ⟨hδ, by linarith⟩, ?_⟩
  filter_upwards [hC, hU, hB, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop 1,
    hdrift.eventually (ge_mem_nhds (half_pos hε))] with n hCn hUn hBn hn hnδ hmn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hCn' : ∀ x, movingPrefixDensity (movingStepLaw μ θ hθsum) m B n a x ≤ C' :=
    fun x => (hCn x).trans (by rw [hC'_def]; linarith [le_max_left C 0])
  change (movingWalkLaw (movingStepLaw μ θ hθsum) m B n : Measure (D 1 ℝ))
    (initialExceed c (ε / 2)) ≤ ENNReal.ofReal (η / (2 * C')) at hUn
  calc
    (movingBridgeLaw μ m B n (hpos n) : Measure (D 1 ℝ)) (windowExceed (1 - δ) ε) ≤
        (movingBridgeLaw μ m B n (hpos n) : Measure (D 1 ℝ))
          (initialExceed (2 * δ) (ε / 2)) :=
      movingBridgeLaw_windowExceed_le_initial μ θ m B hθsum (hpos n) hn hBn hδ hδ1
        hnδ hmn
    _ ≤ ENNReal.ofReal C' * (movingWalkLaw (movingStepLaw μ θ hθsum) m B n :
          Measure (D 1 ℝ)) (initialExceed (2 * δ) (ε / 2)) :=
      movingBridgeLaw_initialExceed_le_of_ne_zero μ θ m hθsum B ha (hpos n) hBn.ne' hCn'
        (by linarith)
        (by rw [h2δ]; exact hc'a)
    _ ≤ ENNReal.ofReal C' * (movingWalkLaw (movingStepLaw μ θ hθsum) m B n :
          Measure (D 1 ℝ)) (initialExceed c (ε / 2)) := by
      gcongr
      exact initialExceed_mono (by rw [h2δ]; exact min_le_left _ _)
    _ ≤ ENNReal.ofReal C' * ENNReal.ofReal (η / (2 * C')) := by gcongr
    _ = ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_mul hC'.le]
      congr 1
      field_simp
    _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)

/-- Bulk specialization of `movingBridge_terminalWindow_of_initial_bound`. -/
theorem movingBridge_terminalWindow_of_bound (μ : PMF ℕ) (θ : ℕ → ℝ) (m : ℕ → ℕ)
    (hμexp : ∃ η : ℝ, HasExponentialMomentNeighborhood μ η)
    (hθ : Tendsto θ atTop (𝓝 0))
    (hθsum : ∀ n, Summable (fun k : ℕ => Real.exp (θ n * (k : ℝ)) * (μ k).toReal))
    {σ lambda : ℝ} (hσ : 0 < σ) (hvar : stepVariance μ = σ ^ 2)
    (hend : Tendsto
      (fun n => ((m n : ℝ) - (n : ℝ) * stepMean (movingStepLaw μ θ hθsum n)) /
        Real.sqrt (n : ℝ)) atTop (𝓝 lambda))
    (hpos : ∀ n, 0 < WeightedBridge.normalizer (stepWeights μ) n (m n))
    {a : ℝ≥0} (ha : a ∈ Ioo (0 : ℝ≥0) 1)
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x : D (a : ℝ) ℝ,
      movingPrefixDensity (movingStepLaw μ θ hθsum) m (bulkNorm σ) n a x ≤ C)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
      (movingBridgeLaw μ m (bulkNorm σ) n (hpos n) : Measure (D 1 ℝ))
        (windowExceed (1 - δ) ε) < ENNReal.ofReal η := by
  apply movingBridge_terminalWindow_of_initial_bound μ θ m hθsum (bulkNorm σ) _
    (tendsto_endpoint_drift hσ (tendsto_stepMean_movingStepLaw μ θ hμexp hθ hθsum) hend) _
    hpos ha hbound hε hη
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [bulkNorm_eq_mul_sqrt hσ]
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  · intro r q hr hq
    obtain ⟨c, hc, -, hU⟩ :=
      exists_movingWalkLaw_initialExceed_le μ θ m hμexp hθ hθsum hσ hvar hend hr hq
    exact ⟨c, hc, hU⟩

end BGW.Probability.BridgeConvergence
