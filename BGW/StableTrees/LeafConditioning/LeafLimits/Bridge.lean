/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.LeafLimits.Defs
public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
import BGW.StableTrees.LeafConditioning.Conditioning.StrongMarkov
public import BGW.StableTrees.LeafConditioning.Vervaat.Discrete
import BGW.StableTrees.LeafConditioning.Vervaat.MarkTime
import BGW.StableTrees.RealAttractionBounds
import BGW.Probability.SkorokhodRepresentation
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
Adapted from the formalization accompanying [Kortchemski2012],
`BGWLeaves/LeafLimits/Bridge.lean`.

# The bridge invariance principle of Theorem 6.1

The bridge invariance principle inside Theorem 6.1, for arbitrary admissible normings.
Lemma 6.10 gives the exact stopped-prefix density. The signed local estimate 6.11 and regular
variation identify its moving-endpoint limit; Fatou and open-set portmanteau remove the cut-offs
without atom choices, since all tilted laws are probability measures. Polynomial control of the
conditioning denominator transfers exponential clock concentration to the bridge laws.

For a target prefix `a`, Lemma 5.7 is applied first at `b > a`, with the time factor
`b T_n/T_(bn)` and a positive modification off the good event. The whole-interval result combines
these prefixes with the terminal control of `BridgeTerminal` by
`Skorokhod.tendsto_of_tendsto_restrict_of_oscillation`.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.LeafLimits.Bridge

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees BGW.LocallyFinite BGW.StableTrees.Attraction
open BGW.StableTrees.LeafConditioning.Conditioning.StrongMarkov
open BGW.StableTrees.LeafConditioning.Vervaat.Discrete
open BGW.StableTrees.LeafConditioning.Vervaat.MarkTime
open scoped ENNReal NNReal Topology

/-- The two encodings of the stopped bridge event agree, including the finite-clock condition. -/

theorem bridgeAtMark_eq_walkStopEvent (n : ℕ) : bridgeAtMark n = walkStopEvent n (-1) := by
  ext ω
  constructor
  · rintro ⟨m, hm, hs⟩
    refine ⟨?_, ?_⟩
    · rw [walkLeafTime_eq_of_isMarkTime hm]
      exact ENat.natCast_ne_top m
    · simpa [walkStopPos, walkLeafTime_eq_of_isMarkTime hm] using hs
  · rintro ⟨hfinite, hs⟩
    have hex : ∃ m, IsMarkTime n ω m := by
      by_contra h
      apply hfinite
      have h' : ¬ ∃ m, walkLeafCount ω m = n := by
        rwa [← exists_isMarkTime_iff]
      unfold walkLeafTime
      simp only [iInf_eq_top]
      intro m hm
      exact (h' ⟨m, hm⟩).elim
    obtain ⟨m, hm⟩ := hex
    refine ⟨m, hm, ?_⟩
    simpa [walkStopPos, walkLeafTime_eq_of_isMarkTime hm] using hs

/-- Lemma 6.10 under the actual probability law used by the invariance principle. -/

theorem lintegral_bridgeWalkLaw_stopPath {μ : PMF ℕ} (h0 : μ 0 ≠ 0) {n k : ℕ}
    (hn : 1 ≤ n) (hadm : LeafAdmissible μ n) (hkn : k < n) (f : List ℤ → ℝ≥0∞) :
    ∫⁻ ω, f (walkStopPath ω k) ∂(bridgeWalkLaw μ n).toMeasure =
      ∫⁻ ω, f (walkStopPath ω k) * (chi μ (n - k) (walkStopPos ω k) / chi μ n 0)
        ∂iidWalk μ := by
  rw [coe_bridgeWalkLaw ((iidWalk_bridgeAtMark_ne_zero_iff μ hn).mpr hadm),
    bridgeAtMark_eq_walkStopEvent]
  exact lintegral_cond_walkStopEvent_eq_mul_chi_div h0 hkn f

/-- On the conditioning event, at least `n` increments have been read. -/

theorem le_markTime_of_bridgeAtMark {n : ℕ} {ω : ℕ → ℕ} (hω : ω ∈ bridgeAtMark n) :
    n ≤ markTime n ω := by
  obtain ⟨m, hm, -⟩ := hω
  rw [markTime_eq_of_isMarkTime hm, ← hm.1]
  unfold walkLeafCount
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The lower bound on the stopped clock also holds under its probability law. -/

theorem ae_le_markTime {μ : PMF ℕ} {n : ℕ} (hn : 1 ≤ n) (hadm : LeafAdmissible μ n) :
    ∀ᵐ ω ∂(bridgeWalkLaw μ n).toMeasure, n ≤ markTime n ω := by
  rw [coe_bridgeWalkLaw ((iidWalk_bridgeAtMark_ne_zero_iff μ hn).mpr hadm)]
  filter_upwards [ae_cond_mem (measurableSet_bridgeAtMark n)] with ω hω
  exact le_markTime_of_bridgeAtMark hω

/-- Altering finitely many norming values leaves the stopped path laws eventually unchanged.
The clock lower bound is used only on the conditioning event, avoiding its junk value at
infinity. -/

theorem eventually_map_bridgeWalkPath_eq {μ : PMF ℕ} {B B' : ℕ → ℝ}
    (hBB' : ∀ᶠ n in atTop, B n = B' n) {q : ℕ → ℕ}
    (hqtop : Tendsto q atTop atTop) (hq : ∀ k, LeafAdmissible μ (q k)) :
    ∀ᶠ k in atTop, (bridgeWalkLaw μ (q k)).map (bridgeWalkPath B (q k)) =
      (bridgeWalkLaw μ (q k)).map (bridgeWalkPath B' (q k)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hBB'
  filter_upwards [hqtop.eventually_ge_atTop (max N 1)] with k hk
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
  apply Measure.map_congr
  filter_upwards [ae_le_markTime (by omega) (hq k)] with ω hω
  unfold bridgeWalkPath
  rw [hN _ (by omega)]

/-- The terminal value is the final step `-1`, rather than zero. -/

theorem partialSum_walkIncr (ω : ℕ → ℕ) (m : ℕ) :
    BGW.Probability.RealWalk.partialSum (walkIncr ω) m = (walkSum ω m : ℝ) := by
  simp [BGW.Probability.RealWalk.partialSum, walkIncr, walkSum, Int.cast_sum]

/-- Before the `k`-th mark, the stopped walk path agrees with the walk sum. -/
theorem walkStopPath_getD (ω : ℕ → ℕ) (k i : ℕ) (hi : i ≤ markTime k ω) :
    (walkStopPath ω k).getD i 0 = walkSum ω i := by
  unfold walkStopPath
  rw [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show i < (walkLeafTime ω k).toNat + 1 by exact Nat.lt_succ_of_le hi)]
  rfl

/-- The leaf-clock path is the normalized stopped walk path evaluated at its scaled time. -/
theorem leafClockPath_apply_stopPath (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : ℕ → ℕ) (t : Set.Icc (0 : ℝ) a) :
    leafClockPath p B n ha ω t =
      (((walkStopPath ω ⌊a * n⌋₊).getD
        ⌊(leafClock ω (a * n) : ℝ) * min (1 / a * (t : ℝ)) 1⌋₊ 0 : ℤ) : ℝ) /
          B ⌊(n : ℝ) / p⌋₊ := by
  change 1 * (BGW.Probability.RealWalk.partialSum (walkIncr ω) _ / _) = _
  rw [one_mul, partialSum_walkIncr, walkStopPath_getD]
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (min_le_right _ _)

/-- The leaf-clock path depends on the walk only through its stopped path. -/
theorem leafClockPath_eq_of_walkStopPath_eq (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) {ω ω' : ℕ → ℕ}
    (h : walkStopPath ω ⌊a * n⌋₊ = walkStopPath ω' ⌊a * n⌋₊) :
    leafClockPath p B n ha ω = leafClockPath p B n ha ω' := by
  have hl := congrArg List.length h
  simp only [walkStopPath, List.length_map, List.length_range] at hl
  have hm : leafClock ω (a * n) = leafClock ω' (a * n) := Nat.add_right_cancel hl
  apply Skorokhod.ext
  intro t
  rw [leafClockPath_apply_stopPath, leafClockPath_apply_stopPath, h, hm]

/-- The leaf-clock path factors as a deterministic function of the stopped walk path. -/
theorem exists_leafClockPath_eq_comp_stopPath (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) :
    ∃ F : List ℤ → Skorokhod.D a ℝ, ∀ ω,
      F (walkStopPath ω ⌊a * n⌋₊) = leafClockPath p B n ha ω := by
  classical
  let F : List ℤ → Skorokhod.D a ℝ := fun z =>
    if hz : ∃ ω, walkStopPath ω ⌊a * n⌋₊ = z then
      leafClockPath p B n ha (Classical.choose hz)
    else leafClockPath p B n ha (fun _ => 0)
  refine ⟨F, fun ω => ?_⟩
  dsimp only [F]
  have hω : ∃ ω', walkStopPath ω' ⌊a * n⌋₊ =
      walkStopPath ω ⌊a * n⌋₊ := ⟨ω, rfl⟩
  rw [dite_eq_left hω]
  exact leafClockPath_eq_of_walkStopPath_eq p B n ha (Classical.choose_spec hω)

/-- Integration against the bridge walk law is integration against the iid walk with the bridge
density. -/
theorem lintegral_bridgeWalkLaw_leafClockPath {μ : PMF ℕ} (h0 : μ 0 ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) (hadm : LeafAdmissible μ n) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (p : ℝ) (B : ℕ → ℝ)
    (g : Skorokhod.D a ℝ → ℝ≥0∞) :
    ∫⁻ ω, g (leafClockPath p B n ha ω) ∂(bridgeWalkLaw μ n).toMeasure =
      ∫⁻ ω, g (leafClockPath p B n ha ω) *
        (chi μ (n - ⌊a * n⌋₊) (walkStopPos ω ⌊a * n⌋₊) /
          chi μ n 0) ∂iidWalk μ := by
  obtain ⟨F, hF⟩ := exists_leafClockPath_eq_comp_stopPath p B n ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkn : ⌊a * n⌋₊ < n := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
  simpa only [Function.comp_def, hF] using lintegral_bridgeWalkLaw_stopPath h0 hn hadm hkn (g ∘ F)

/-- The terminal value of the leaf-clock path is the normalized stopped position. -/
theorem leafClockPath_end (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (ω : ℕ → ℕ) :
    leafClockPath p B n ha ω ⟨a, ha.le, le_rfl⟩ =
      (walkStopPos ω ⌊a * n⌋₊ : ℝ) / B ⌊(n : ℝ) / p⌋₊ := by
  change 1 * (BGW.Probability.RealWalk.partialSum (walkIncr ω)
    ⌊(leafClock ω (a * n) : ℝ) * min (1 / a * a) 1⌋₊ / _) = _
  rw [one_div_mul_cancel ha.ne', min_self, mul_one, Nat.floor_natCast,
    partialSum_walkIncr, one_mul]
  rfl


/-- Nonnegative change of density preserves weak convergence when the densities converge
along convergent path sequences. Normalization of the probability laws prevents loss of mass.
Fatou and the open-set portmanteau criterion perform the cut-off removal without atom choices. -/

theorem tendsto_reweighted {S : Type*} [MetricSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] {P R : ℕ → ProbabilityMeasure S}
    {Q L : ProbabilityMeasure S} (hP : Tendsto P atTop (𝓝 Q))
    (w : ℕ → S → ℝ≥0∞) (v : S → ℝ≥0∞)
    (hw : ∀ n, Measurable (w n)) (hv : Measurable v)
    (hR : ∀ᶠ n in atTop, (R n).toMeasure = (P n).toMeasure.withDensity (w n))
    (hL : L.toMeasure = Q.toMeasure.withDensity v)
    (hweight : ∀ (x : ℕ → S) (y : S), Tendsto x atTop (𝓝 y) →
      Tendsto (fun n => w n (x n)) atTop (𝓝 (v y))) :
    Tendsto R atTop (𝓝 L) := by
  classical
  obtain ⟨X, Y, hXm, hYm, hXlaw, hYlaw, hXY⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto hP
  apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  let f : ℕ → unitInterval → ℝ≥0∞ := fun n ω => G.indicator (w n) (X n ω)
  let g : unitInterval → ℝ≥0∞ := fun ω => G.indicator v (Y ω)
  have hfm (n : ℕ) : Measurable (f n) :=
    ((hw n).indicator hG.measurableSet).comp (hXm n)
  have hpoint : ∀ᵐ ω ∂(volume : Measure unitInterval),
      g ω ≤ liminf (fun n => f n ω) atTop := by
    filter_upwards [hXY] with ω hω
    by_cases hy : Y ω ∈ G
    · have he : ∀ᶠ n in atTop, X n ω ∈ G := hω.eventually (hG.mem_nhds hy)
      have ht := (hweight (fun n => X n ω) (Y ω) hω).congr'
        (he.mono fun n hn => (Set.indicator_of_mem hn (w n)).symm)
      simpa only [g, Set.indicator_of_mem hy] using ht.liminf_eq.ge
    · simp only [g, Set.indicator_of_notMem hy, zero_le]
  have hsrc : ∀ᶠ n in atTop,
      (∫⁻ ω, f n ω ∂(volume : Measure unitInterval)) = (R n).toMeasure G := by
    filter_upwards [hR] with n hn
    rw [hn, withDensity_apply _ hG.measurableSet, ← lintegral_indicator hG.measurableSet,
      ← hXlaw n, lintegral_map ((hw n).indicator hG.measurableSet) (hXm n)]
  have htgt : (∫⁻ ω, g ω ∂(volume : Measure unitInterval)) = L.toMeasure G := by
    rw [hL, withDensity_apply _ hG.measurableSet, ← lintegral_indicator hG.measurableSet,
      ← hYlaw, lintegral_map (hv.indicator hG.measurableSet) hYm]
  calc
    L.toMeasure G = ∫⁻ ω, g ω ∂(volume : Measure unitInterval) := htgt.symm
    _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂(volume : Measure unitInterval) :=
      lintegral_mono_ae hpoint
    _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂(volume : Measure unitInterval)) atTop :=
      lintegral_liminf_le hfm
    _ = liminf (fun n => (R n).toMeasure G) atTop := liminf_congr hsrc

/-- The norming index at scale `p` is `⌊n / p⌋₊`. -/
noncomputable def leafNormIndex (p : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / p⌋₊

/-- At positive scale, the norming index tends to infinity. -/
theorem tendsto_leafNormIndex {p : ℝ} (hp : 0 < p) :
    Tendsto (leafNormIndex p) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hp)

/-- At positive scale, the norming index grows asymptotically like `n / p`. -/
theorem leafNormIndex_ratio {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (leafNormIndex p n : ℝ) / n) atTop (𝓝 (1 / p)) := by
  simpa only [Function.comp_def, leafNormIndex, one_div_mul_eq_div] using
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / p)
      (one_div_pos.mpr hp).le).comp tendsto_natCast_atTop_atTop

/-- For `a < 1`, the floor mark at `a * n` is at most `n`. -/
theorem floor_mark_le {a : ℝ} (ha : a < 1) (n : ℕ) : ⌊a * n⌋₊ ≤ n :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ha.le)

/-- For `0 ≤ a < 1`, the remaining mark count has asymptotic ratio `1 - a`. -/
theorem remaining_mark_ratio {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ => ((n - ⌊a * n⌋₊ : ℕ) : ℝ) / n) atTop (𝓝 (1 - a)) := by
  have hf := (tendsto_nat_floor_mul_div_atTop (R := ℝ) ha).comp tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp_def]
  rw [Nat.cast_sub (floor_mark_le ha1 n), sub_div, div_self (by exact_mod_cast hn)]

/-- For `0 ≤ a < 1`, the remaining mark count tends to infinity. -/
theorem tendsto_remaining_mark {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ => n - ⌊a * n⌋₊) atTop atTop :=
  Scalar.tendsto_natCast_of_div (sub_pos.mpr ha1) (remaining_mark_ratio ha ha1)

/-- The norming index of the remaining mark count has asymptotic ratio `1 - a` to the full
index. -/
theorem leafNormIndex_remaining_ratio {p a : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun n : ℕ => (leafNormIndex p (n - ⌊a * n⌋₊) : ℝ) / leafNormIndex p n)
      atTop (𝓝 (1 - a)) := by
  have ht := (((leafNormIndex_ratio hp).comp (tendsto_remaining_mark ha ha1)).mul
    (remaining_mark_ratio ha ha1)).div (leafNormIndex_ratio hp) (one_div_ne_zero hp.ne')
  have hc : (1 / p * (1 - a)) / (1 / p) = 1 - a := by field_simp
  rw [hc] at ht
  apply ht.congr'
  filter_upwards [(tendsto_remaining_mark ha ha1).eventually_ne_atTop 0,
    eventually_ne_atTop 0] with n hr hn
  simp only [Function.comp_def, Pi.div_apply]
  field_simp

/-- Every real stable-attraction norming is eventually bounded by a positive constant times
`n^2`. -/
theorem attracted_norming_poly_bound {ν : ProbabilityMeasure ℝ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted ν θ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, B n ≤ C * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := hB.potter_upper (ε' := 1) (A := 2) zero_lt_one (by norm_num)
  obtain ⟨Npos, hpos⟩ := eventually_atTop.mp hB.pos
  let M := max 1 (max N Npos)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMN : N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hBM : 0 < B M := hpos M ((le_max_right _ _).trans (le_max_right _ _))
  have hρ : 1 / θ ≤ 1 := (div_le_one (by linarith [hB.index_mem.1])).mpr hB.index_mem.1.le
  refine ⟨2 * B M, by positivity, eventually_atTop.mpr ⟨M, fun n hn => ?_⟩⟩
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hratio : 1 ≤ (n : ℝ) / M := (le_div_iff₀ (by positivity)).mpr (by
    simpa only [one_mul] using (show (M : ℝ) ≤ n by exact_mod_cast hn))
  have hle : (n : ℝ) / M ≤ n := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hupper := hN M hMN n (hMN.trans hn)
  have hpow (e : ℝ) (he : e ≤ 2) : ((n : ℝ) / M)^e ≤ (n : ℝ)^2 := by
    calc
      _ ≤ ((n : ℝ) / M)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hratio he
      _ = ((n : ℝ) / M)^2 := Real.rpow_two _
      _ ≤ (n : ℝ)^2 := by
        nlinarith [div_nonneg (Nat.cast_nonneg n)
          (show (0 : ℝ) ≤ M from Nat.cast_nonneg M)]
  have hmax : max (((n : ℝ) / M)^(1 / θ + 1)) (((n : ℝ) / M)^(1 / θ - 1)) ≤ (n : ℝ)^2 :=
    max_le (hpow _ (by linarith)) (hpow _ (by linarith))
  have hbound : B n / B M ≤ 2 * (n : ℝ)^2 :=
    hupper.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))
  have := (div_le_iff₀ hBM).mp hbound
  nlinarith

/-- The real bridge-walk probability is bounded by the iid probability divided by the bridge
mass. -/
theorem bridge_real_le {μ : PMF ℕ} {n : ℕ} (hn : 1 ≤ n) (hadm : LeafAdmissible μ n)
    (s : Set (ℕ → ℕ)) :
    (bridgeWalkLaw μ n).toMeasure.real s ≤ (1 / (chi μ n 0).toReal) * (iidWalk μ).real s := by
  have hχ : iidWalk μ (bridgeAtMark n) = chi μ n 0 := by
    simp only [chi, sub_zero, ← bridgeAtMark_eq_walkStopEvent]
  rw [coe_bridgeWalkLaw ((iidWalk_bridgeAtMark_ne_zero_iff μ hn).mpr hadm)]
  simp only [Measure.real, cond_apply (measurableSet_bridgeAtMark n), ENNReal.toReal_mul,
    ENNReal.toReal_inv, hχ, one_div]
  exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right) (by positivity)

end BGW.StableTrees.LeafConditioning.LeafLimits.Bridge
