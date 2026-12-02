/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.StableTrees.LeafConditioning.ClassicalLimits.Defs
import BGW.StableTrees.LeafConditioning.ClassicalLimits.Perturbation
public import BGW.StableTrees.RealAttractionInteger
public import BGW.StableTrees.StableProcessLaw
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# A shared clocked-walk FCLT

The supplier starts with the original offspring increments and a measurable natural-valued clock.
Almost-sure convergence of the clock ratio replaces any independence assumption. The shared path
scaling comes from [Kortchemski2012], Lemma 6.2(ii). The path and its measurability are defined for
arbitrary parameters; the convergence theorem assumes a positive clock rate and stable attraction
of the offspring increments.
-/

@[expose] public section

namespace BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk

open MeasureTheory ProbabilityTheory Filter BGW
open BGW.StableTrees
open scoped ENNReal Topology

noncomputable section

/-- At `t ∈ [0,a]`, including `t = a`, the path value is
`W_{⌊(t/a) T_{⌊a n⌋₊} ω⌋₊} / B_{⌊n/p⌋₊}`, where `W` has increments `walkIncr ω`.
The definition uses `Skorokhod.timeSpaceScale` of `Skorokhod.realStepPath` and requires `a > 0`;
`p` and `B` are arbitrary, with no first-hit interpretation built in. If `p ≤ 0`, natural floor
selects `B 0`. A zero clock or zero normalizer yields the zero path. -/
def clockedPath (T : ℕ → (ℕ → ℕ) → ℕ) (p : ℝ) (B : ℕ → ℝ) (n : ℕ)
    {a : ℝ} (ha : 0 < a) (ω : ℕ → ℕ) : Skorokhod.D a ℝ :=
  Skorokhod.timeSpaceScale a zero_le_one
    (Skorokhod.realStepPath 1 (T ⌊a * (n : ℝ)⌋₊ ω) (B ⌊(n : ℝ) / p⌋₊)
      (walkIncr ω), 1, ⟨1 / a, Set.mem_Ioi.mpr (one_div_pos.mpr ha)⟩)

/-- Every fixed-`n` clocked path is measurable when every fixed clock coordinate is measurable. -/
theorem measurable_clockedPath {T : ℕ → (ℕ → ℕ) → ℕ} (hTm : ∀ m, Measurable (T m))
    (p : ℝ) (B : ℕ → ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Measurable (clockedPath T p B n ha) := by
  have hstep : Measurable (fun ω : ℕ → ℕ =>
      Skorokhod.realStepPath 1 (T ⌊a * (n : ℝ)⌋₊ ω) (B ⌊(n : ℝ) / p⌋₊)
        (walkIncr ω)) :=
    measurable_comp_nat (G := fun k ω => Skorokhod.realStepPath 1 k (B ⌊(n : ℝ) / p⌋₊)
      (walkIncr ω)) (hTm _)
      (fun k => (Skorokhod.measurable_realStepPath 1 k _).comp measurable_walkIncr)
  exact (measurable_timeSpaceScale (E := ℝ) a zero_le_one).comp
    (hstep.prodMk (measurable_const.prodMk measurable_const))

/-- The offspring coordinates induce the canonical real iid walk law. -/
private theorem map_walkIncr (μ : PMF ℕ) :
    (walkLawPM μ).map walkIncr = BGW.Probability.RealWalk.iidLaw (realOffspringStepLaw μ) := by
  apply Subtype.ext
  change (Measure.infinitePi (fun _ : ℕ => μ.toMeasure)).map walkIncr =
    Measure.infinitePi (fun _ : ℕ =>
      ((μ.toMeasure.map (fun k : ℕ => (k : ℤ) - 1)).map (fun z : ℤ => (z : ℝ))))
  calc
    _ = Measure.infinitePi (fun _ : ℕ => μ.toMeasure.map (fun k : ℕ => (k : ℝ) - 1)) :=
      Measure.infinitePi_map_pi (μ := fun _ : ℕ => μ.toMeasure)
        (f := fun _ (k : ℕ) => (k : ℝ) - 1) (fun _ => by fun_prop)
    _ = _ := by
      congr 1
      funext i
      rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
      congr 1
      funext k
      simp

/-- FCLT on the original offspring probability space. -/
private theorem tendsto_walk_stepPath {μ : PMF ℕ} {θ : ℝ} {B : ℕ → ℝ}
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun n : ℕ => (walkLawPM μ).map
      (fun ω => Skorokhod.realStepPath T n (B n) (walkIncr ω))) atTop
        (𝓝 (stableProcessLaw θ T)) := by
  have heq (n : ℕ) : (walkLawPM μ).map
      (fun ω => Skorokhod.realStepPath T n (B n) (walkIncr ω)) =
        stepPathLaw (realOffspringStepLaw μ) T B n := by
    rw [stepPathLaw, ← map_walkIncr μ]
    apply Subtype.ext
    exact (Measure.map_map (Skorokhod.measurable_realStepPath T n (B n))
      measurable_walkIncr).symm
  simpa only [heq] using hB.tendsto_stepPathLaw hT

/-- Almost sure convergence gives the strict probability tails used by Slutsky. -/
private theorem error_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (f : ℕ → Ω → ℝ) (c : ℝ)
    (hm : ∀ n, Measurable (f n))
    (ht : ∀ᵐ ω ∂P.toMeasure, Tendsto (fun n => f n ω) atTop (𝓝 c)) :
    ∀ ε > 0, Tendsto (fun n => P.toMeasure.real {ω | ε < dist (f n ω) c})
      atTop (𝓝 0) := by
  have hi : TendstoInMeasure P.toMeasure f atTop (fun _ => c) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) ht
  intro ε hε
  have hge : Tendsto (fun n => P.toMeasure.real {ω | ε ≤ dist (f n ω) c})
      atTop (𝓝 0) := (tendstoInMeasure_iff_measureReal_dist.mp hi) ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) ?_ hge
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change ε ≤ dist (f n ω) c
  exact le_of_lt hω

/-- On the event that the clock fits in the horizon, scaling the fixed step path is exact. -/
private theorem scale_step_eq {a : ℝ} (ha : 0 < a) {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    (hbound : (m : ℝ) / (a * q) ≤ 2) (b : ℝ) (ω : ℕ → ℝ) :
    Skorokhod.timeSpaceScale a (by positivity : 0 ≤ 2 * a)
      (Skorokhod.realStepPath (2 * a) q b ω, 1,
        ⟨(m : ℝ) / (a * q), by change 0 < (m : ℝ) / (a * q); positivity⟩) =
      Skorokhod.timeSpaceScale a zero_le_one
        (Skorokhod.realStepPath 1 m b ω, 1, ⟨1 / a, one_div_pos.mpr ha⟩) := by
  apply Skorokhod.ext
  intro t
  have hleft : (m : ℝ) / (a * q) * (t : ℝ) ≤ 2 * a :=
    mul_le_mul hbound t.2.2 t.2.1 (by norm_num)
  have hright : 1 / a * (t : ℝ) ≤ 1 := by
    rw [one_div_mul_eq_div, div_le_one ha]
    exact t.2.2
  change 1 * (BGW.Probability.RealWalk.partialSum ω
      ⌊(q : ℝ) * min ((m : ℝ) / (a * q) * (t : ℝ)) (2 * a)⌋₊ / b) =
    1 * (BGW.Probability.RealWalk.partialSum ω
      ⌊(m : ℝ) * min (1 / a * (t : ℝ)) 1⌋₊ / b)
  rw [min_eq_left hleft, min_eq_left hright]
  have heq : (q : ℝ) * ((m : ℝ) / (a * q) * (t : ℝ)) =
      (m : ℝ) * (1 / a * (t : ℝ)) := by
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [ha.ne', hqR]
  rw [heq]

/-- The deterministic indices used for the FCLT at the leaf normalization. -/
private noncomputable def clockIndex (p : ℝ) (n : ℕ) : ℕ := max ⌊(n : ℝ) / p⌋₊ 1

private theorem clockIndex_pos (p : ℝ) (n : ℕ) : 0 < clockIndex p n :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)

private theorem clockIndex_eventually {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, clockIndex p n = ⌊(n : ℝ) / p⌋₊ := by
  have ht : Tendsto (fun n : ℕ => ⌊(n : ℝ) / p⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hp)
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  exact max_eq_left hn

private theorem tendsto_clockIndex {p : ℝ} (hp : 0 < p) :
    Tendsto (clockIndex p) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => ⌊(n : ℝ) / p⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hp)
  exact ht.congr' ((clockIndex_eventually hp).mono fun _ h => h.symm)

private theorem clockIndex_ratio {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (clockIndex p n : ℝ) / n) atTop (𝓝 (1 / p)) := by
  have ht := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / p)
    (one_div_pos.mpr hp).le).comp tendsto_natCast_atTop_atTop
  apply ht.congr'
  filter_upwards [clockIndex_eventually hp] with n hn
  change (⌊(1 / p) * (n : ℝ)⌋₊ : ℝ) / n = (clockIndex p n : ℝ) / n
  rw [hn, show (1 / p) * (n : ℝ) = (n : ℝ) / p by ring]

/-- A strictly positive modification of the random clock factor. -/
private noncomputable def clockFactor (T : ℕ → (ℕ → ℕ) → ℕ) (p a : ℝ) (ha : 0 < a)
    (n : ℕ) (ω : ℕ → ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨(max (T ⌊a * (n : ℝ)⌋₊ ω) 1 : ℕ) / (a * clockIndex p n),
    div_pos (by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
      (mul_pos ha (by exact_mod_cast clockIndex_pos p n))⟩

private theorem measurable_clockFactor {T : ℕ → (ℕ → ℕ) → ℕ}
    (hTm : ∀ m, Measurable (T m)) (p a : ℝ) (ha : 0 < a) (n : ℕ) :
    Measurable (fun ω => (clockFactor T p a ha n ω : ℝ)) := by
  exact (measurable_from_nat (f := fun k : ℕ => (max k 1 : ℕ) / (a * clockIndex p n))).comp
    (hTm _)

/-- The positive clock factors tend to one almost surely. -/
private theorem ae_tendsto_clockFactor {μ : PMF ℕ} {T : ℕ → (ℕ → ℕ) → ℕ} {p : ℝ}
    (hp : 0 < p) (hT : ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun m : ℕ => (T m ω : ℝ) / m) atTop (𝓝 (1 / p)))
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun n => (clockFactor T p a ha n ω : ℝ)) atTop (𝓝 1) := by
  have hm : Tendsto (fun n : ℕ => ⌊a * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hmr : Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 a) := by
    simpa only [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) ha.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT] with ω hω
  have hc : Tendsto (fun n : ℕ => (T ⌊a * (n : ℝ)⌋₊ ω : ℝ) / n) atTop
      (𝓝 ((1 / p) * a)) := by
    have h := (hω.comp hm).mul hmr
    apply h.congr'
    filter_upwards [hm.eventually (eventually_ne_atTop 0)] with n hn
    dsimp [Function.comp_def]
    rw [div_mul_div_cancel₀ (by exact_mod_cast hn)]
  have hcpos : ∀ᶠ n : ℕ in atTop, 0 < T ⌊a * (n : ℝ)⌋₊ ω := by
    filter_upwards [hc.eventually (lt_mem_nhds (mul_pos (one_div_pos.mpr hp) ha))] with n hn
    have := (pos_of_mul_pos_left (show 0 <
      (T ⌊a * (n : ℝ)⌋₊ ω : ℝ) * (n : ℝ)⁻¹ from hn)
      (inv_nonneg.mpr (Nat.cast_nonneg n)))
    exact_mod_cast this
  have hcmax : Tendsto (fun n : ℕ => (max (T ⌊a * (n : ℝ)⌋₊ ω) 1 : ℕ) / (n : ℝ))
      atTop (𝓝 ((1 / p) * a)) := by
    apply hc.congr'
    filter_upwards [hcpos] with n hn
    rw [max_eq_left (Nat.succ_le_iff.mpr hn)]
  have hden := (clockIndex_ratio hp).const_mul a
  have hr := hcmax.div hden (ne_of_gt (mul_pos ha (one_div_pos.mpr hp)))
  have hlimit : ((1 / p) * a) / (a * (1 / p)) = 1 := by
    rw [mul_comm, div_self (ne_of_gt (mul_pos ha (one_div_pos.mpr hp)))]
  rw [hlimit] at hr
  apply hr.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  dsimp [clockFactor]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp [hnR]

private theorem ae_eventually_clock_pos_of_ratio {μ : PMF ℕ} {T : ℕ → (ℕ → ℕ) → ℕ}
    {p : ℝ}
    (hp : 0 < p) (hT : ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun m : ℕ => (T m ω : ℝ) / m) atTop (𝓝 (1 / p)))
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      ∀ᶠ n : ℕ in atTop, 0 < T ⌊a * (n : ℝ)⌋₊ ω := by
  have hm : Tendsto (fun n : ℕ => ⌊a * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have hmr : Tendsto (fun n : ℕ => (⌊a * (n : ℝ)⌋₊ : ℝ) / n) atTop (𝓝 a) := by
    simpa only [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop (R := ℝ) ha.le).comp tendsto_natCast_atTop_atTop
  filter_upwards [hT] with ω hω
  have hc : Tendsto (fun n : ℕ => (T ⌊a * (n : ℝ)⌋₊ ω : ℝ) / n) atTop
      (𝓝 ((1 / p) * a)) := by
    have h := (hω.comp hm).mul hmr
    apply h.congr'
    filter_upwards [hm.eventually (eventually_ne_atTop 0)] with n hn
    dsimp [Function.comp_def]
    rw [div_mul_div_cancel₀ (by exact_mod_cast hn)]
  filter_upwards [hc.eventually (lt_mem_nhds (mul_pos (one_div_pos.mpr hp) ha))] with n hn
  have := pos_of_mul_pos_left
    (show 0 < (T ⌊a * (n : ℝ)⌋₊ ω : ℝ) * (n : ℝ)⁻¹ from hn)
    (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact_mod_cast this

/-- The shared unconditioned clocked-walk FCLT: a strong clock ratio law and stable attraction of
the original offspring increments imply convergence to the stable process on `[0,a]`, without any
clock/walk independence assumption. -/
theorem tendsto_walkLawPM_map_clockedPath {μ : PMF ℕ} {θ p : ℝ} {B : ℕ → ℝ}
    {T : ℕ → (ℕ → ℕ) → ℕ} (hTm : ∀ m, Measurable (T m)) (hp : 0 < p)
    (hT : ∀ᵐ ω ∂(walkLawPM μ).toMeasure,
      Tendsto (fun m : ℕ => (T m ω : ℝ) / m) atTop (𝓝 (1 / p)))
    (hB : IsRealStableAttracted (realOffspringStepLaw μ) θ B) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (walkLawPM μ).map (clockedPath T p B n ha)) atTop
      (𝓝 (stableProcessLaw θ a)) := by
  let q := clockIndex p
  let Z := fun n ω => Skorokhod.realStepPath (2 * a) (q n) (B (q n)) (walkIncr ω)
  let S := clockFactor T p a ha
  let G := fun n ω => Skorokhod.timeSpaceScale a (by positivity : 0 ≤ 2 * a)
    (Z n ω, (1 : ℝ), S n ω)
  have hZm : ∀ n, Measurable (Z n) := fun n =>
    (Skorokhod.measurable_realStepPath (2 * a) (q n) (B (q n))).comp measurable_walkIncr
  have hSm : ∀ n, Measurable (fun ω => (S n ω : ℝ)) := measurable_clockFactor hTm p a ha
  have hGm : ∀ n, Measurable (G n) := fun n =>
    (measurable_timeSpaceScale a (by positivity : 0 ≤ 2 * a)).comp
      ((hZm n).prodMk (measurable_const.prodMk ((hSm n).subtype_mk)))
  have hZ : Tendsto (fun n => (walkLawPM μ).map (Z n)) atTop
      (𝓝 (stableProcessLaw θ (2 * a))) :=
    (tendsto_walk_stepPath hB (by positivity)).comp (tendsto_clockIndex hp)
  have hS : ∀ ε > 0, Tendsto (fun n => (walkLawPM μ).toMeasure.real
      {ω | ε < dist (S n ω : ℝ) 1}) atTop (𝓝 0) :=
    error_of_ae_tendsto (walkLawPM μ) (fun n ω => (S n ω : ℝ)) 1 hSm
      (ae_tendsto_clockFactor hp hT ha)
  have haT : a < 2 * a := by linarith
  have hG : Tendsto (fun n => (walkLawPM μ).map (G n)) atTop
      (𝓝 (stableProcessLaw θ a)) := by
    have ht := Perturbation.tendsto_map_timeSpaceScale_of_scales_tendsto_one ha haT (fun _ =>
      walkLawPM μ) Z
      (fun _ _ => (1 : ℝ)) S hZm (fun _ => measurable_const) hSm
      (stableProcessLaw θ (2 * a)) hZ
      (ae_continuousAt_stableProcessLaw hB.index_mem (by positivity) _)
      (by intro ε hε; simp [dist_self, not_lt.mpr hε.le]) hS
    rw [map_restrict_stableProcessLaw hB.index_mem ha haT.le] at ht
    exact ht
  have heq : ∀ᵐ ω ∂(walkLawPM μ).toMeasure, ∀ᶠ n : ℕ in atTop,
      clockedPath T p B n ha ω = G n ω := by
    filter_upwards [ae_tendsto_clockFactor hp hT ha, ae_eventually_clock_pos_of_ratio hp hT ha] with
      ω hω hpos
    filter_upwards [hω.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hpos, clockIndex_eventually hp] with n hn hmn hqn
    dsimp [G, Z, S]
    have hbound : (T ⌊a * (n : ℝ)⌋₊ ω : ℝ) / (a * q n) ≤ 2 := by
      simpa only [clockFactor, max_eq_left (Nat.succ_le_iff.mpr hmn)] using hn.le
    have ht := scale_step_eq ha (clockIndex_pos p n) hmn hbound (B (q n)) (walkIncr ω)
    simpa only [clockedPath, clockFactor, max_eq_left (Nat.succ_le_iff.mpr hmn), q, hqn]
      using ht.symm
  let d := fun n ω => dist (clockedPath T p B n ha ω) (G n ω)
  have hdm : ∀ n, Measurable (d n) := fun n =>
    (measurable_clockedPath hTm p B n ha).dist (hGm n)
  have hd : ∀ᵐ ω ∂(walkLawPM μ).toMeasure, Tendsto (fun n => d n ω) atTop (𝓝 0) := by
    filter_upwards [heq] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [hω] with n hn
    simp only [d, hn, dist_self]
  have herr := error_of_ae_tendsto (walkLawPM μ) d 0 hdm hd
  apply BGW.MetricMeasure.tendsto_probabilityMap_of_error_probability
    (fun _ => walkLawPM μ) (fun n => measurable_clockedPath hTm p B n ha) hGm ?_ hG
  intro ε hε
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, d] using herr ε hε

end
end BGW.StableTrees.LeafConditioning.ClassicalLimits.ClockedWalk
