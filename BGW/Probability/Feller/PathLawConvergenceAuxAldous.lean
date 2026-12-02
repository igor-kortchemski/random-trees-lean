/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxApproxStop
import all BGW.Probability.Feller.PathLawConvergenceAuxControl
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# The metric stopping-time increment condition for Feller path laws

On a containment compact, finitely many tests vanishing at infinity detect every pair
of points separated by a prescribed distance. The stopped squared-increment bounds
control the sum of the squared differences of these tests.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty CompactlySupported

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] {T : ℝ}

private theorem finite_tests_of_isCompact [LocallyCompactSpace E]
    {K : Set E} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset C₀(E, ℝ), ∀ a ∈ K, ∀ b ∈ K, ε ≤ dist a b →
      ∃ f ∈ F, (1 : ℝ) / 4 < (f a - f b) ^ 2 := by
  let A : Set (E × E) := (K ×ˢ K) ∩ {z | ε ≤ dist z.1 z.2}
  let U (f : C₀(E, ℝ)) : Set (E × E) := {z | (1 : ℝ) / 4 < (f z.1 - f z.2) ^ 2}
  have hA : IsCompact A :=
    (hK.prod hK).inter_right (isClosed_le continuous_const
      (continuous_fst.dist continuous_snd))
  have hU (f : C₀(E, ℝ)) : IsOpen (U f) :=
    isOpen_lt continuous_const
      (((f.continuous.comp continuous_fst).sub (f.continuous.comp continuous_snd)).pow 2)
  have hcover : A ⊆ ⋃ f, U f := by
    rintro ⟨a, b⟩ ⟨_, hab⟩
    have hne : a ≠ b := by
      intro he
      subst b
      exact hε.not_ge (by simpa using hab)
    obtain ⟨g, hg1, hg0, hgs, _⟩ := exists_continuous_one_zero_of_isCompact
      (isCompact_singleton (x := a)) (isClosed_singleton (x := b)) (by simpa using hne)
    let gc : C_c(E, ℝ) := ⟨g, hgs⟩
    let f : C₀(E, ℝ) := gc
    refine mem_iUnion.mpr ⟨f, ?_⟩
    change (1 : ℝ) / 4 < (g a - g b) ^ 2
    rw [hg1 (mem_singleton _), hg0 (mem_singleton _)]
    norm_num
  obtain ⟨F, hF⟩ := hA.elim_finite_subcover U hU hcover
  refine ⟨F, ?_⟩
  intro a ha b hb hab
  have hpair : (a, b) ∈ A := ⟨⟨ha, hb⟩, hab⟩
  obtain ⟨f, hf, hlarge⟩ := mem_iUnion₂.mp (hF hpair)
  exact ⟨f, hf, hlarge⟩

variable [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
  [LocallyCompactSpace E]

private theorem tendsto_integral_squaredIncrement_stop
    (hT : 0 ≤ T) (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) (x : ℕ → E)
    (τ : ℕ → D T E → Icc (0 : ℝ) T)
    (hτ : ∀ n, IsStopTime (rawPathFiltration (E := E)) (τ n))
    (h : ℕ → ℝ) (hh : ∀ n, 0 ≤ h n) (hhlim : Tendsto h atTop (𝓝 0))
    (f : C₀(E, ℝ)) :
    Tendsto (fun n => ∫ p, squaredIncrement f p (τ n p) (cappedAdd hT (h n) (τ n p))
      ∂((P n).pathLaw (x n) : Measure (D T E))) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun n => hb.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    obtain ⟨δ, hδ, hsmall⟩ := eventually_small_squared_increment S Slimit hS f (half_pos hb)
    have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
    filter_upwards [hsmall, hhlim.eventually (gt_mem_nhds hδ')] with n hSn hn
    have hgap : (h n).toNNReal ≤ δ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hh n)]
      exact le_of_lt hn
    refine (integral_squaredIncrement_stop hT (S n) (P n) (x n) f (hh n)
      (B := b / 2) ?_ (hτ n)).trans_lt (half_lt_self hb)
    intro d hd y
    exact (le_abs_self _).trans (hSn d (hd.trans hgap) y).le

/-- The raw canonical filtration satisfies the Aldous hypothesis for the Feller path laws. -/
private theorem pathLaw_aldous
    (hT : 0 < T) (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) (x : ℕ → E)
    (hcompact : ∀ η > 0, ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop,
      ((P n).pathLaw (x n) : Measure (D T E)) {p | ∃ t, p t ∉ K} ≤ ENNReal.ofReal η) :
    ∀ τ : ℕ → D T E → Set.Icc (0 : ℝ) T,
      (∀ n, BGW.Skorokhod.IsStopTime rawPathFiltration (τ n)) →
      ∀ h : ℕ → ℝ, (∀ n, 0 ≤ h n) → Tendsto h atTop (𝓝 0) →
      ∀ ε > 0, Tendsto
        (fun n => ((P n).pathLaw (x n) : Measure (D T E))
          {p | ε ≤ dist
            (p (Set.projIcc 0 T hT.le ((τ n p : ℝ) + h n))) (p (τ n p))})
        atTop (𝓝 0) := by
  intro τ hτ h hh hhlim ε hε
  classical
  refine ENNReal.tendsto_nhds_zero.mpr fun η hη => ?_
  by_cases hηtop : η = ⊤
  · simp [hηtop]
  let b : ℝ := η.toReal / 2
  have hb : 0 < b := half_pos (ENNReal.toReal_pos hη.ne' hηtop)
  obtain ⟨K, hK, hExit⟩ := hcompact b hb
  obtain ⟨F, hF⟩ := finite_tests_of_isCompact hK hε
  let μ (n : ℕ) : Measure (D T E) := (P n).pathLaw (x n)
  let Z (n : ℕ) (p : D T E) (f : C₀(E, ℝ)) :=
    squaredIncrement f p (τ n p) (cappedAdd hT.le (h n) (τ n p))
  let U (n : ℕ) (p : D T E) := ∑ f ∈ F, Z n p f
  have hZi (n) (f) : Integrable (fun p => Z n p f) (μ n) :=
    integrable_squaredIncrement_stop (μ n) hT.le (h n) f (hτ n)
  have hUi (n) : Integrable (U n) (μ n) := integrable_finsetSum _ fun f _ => hZi n f
  have hlim : Tendsto (fun n => ∫ p, U n p ∂μ n) atTop (𝓝 0) := by
    have hEq (n) : (∫ p, U n p ∂μ n) = ∑ f ∈ F, ∫ p, Z n p f ∂μ n :=
      integral_finsetSum _ fun f _ => hZi n f
    simp_rw [hEq]
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum F
      (fun f _ => tendsto_integral_squaredIncrement_stop hT.le S Slimit P hS x τ hτ h hh hhlim f)
  filter_upwards [hExit, hlim.eventually (gt_mem_nhds (show 0 < b / 4 by positivity))]
    with n hnExit hnU
  let A : Set (D T E) := {p | ∃ t, p t ∉ K}
  let B : Set (D T E) := {p | (1 : ℝ) / 4 ≤ U n p}
  have hBbound : μ n B ≤ ENNReal.ofReal b := by
    have hU₀ : 0 ≤ᵐ[μ n] U n := ae_of_all _ fun p =>
      Finset.sum_nonneg fun f _ =>
        sq_nonneg (f (p (cappedAdd hT.le (h n) (τ n p))) - f (p (τ n p)))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hU₀ (hUi n) (1 / 4)
    have hreal : (μ n).real B ≤ b := by
      change (1 : ℝ) / 4 * (μ n).real B ≤ ∫ p, U n p ∂μ n at hmarkov
      change (∫ p, U n p ∂μ n) < b / 4 at hnU
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ n) B)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsub : {p | ε ≤ dist (p (cappedAdd hT.le (h n) (τ n p))) (p (τ n p))} ⊆ A ∪ B := by
    intro p hp
    by_cases hA : p ∈ A
    · exact Or.inl hA
    · have hm (t : Icc (0 : ℝ) T) : p t ∈ K := by
        by_contra ht
        exact hA ⟨t, ht⟩
      obtain ⟨f, hf, hlarge⟩ := hF _ (hm _) _ (hm _) hp
      exact Or.inr (hlarge.le.trans (Finset.single_le_sum
        (f := fun g => Z n p g) (fun g _ => sq_nonneg _) hf))
  change μ n _ ≤ η
  calc
    _ ≤ μ n (A ∪ B) := measure_mono hsub
    _ ≤ μ n A + μ n B := measure_union_le _ _
    _ ≤ ENNReal.ofReal b + ENNReal.ofReal b := add_le_add hnExit hBbound
    _ = η := by
      rw [← ENNReal.ofReal_add hb.le hb.le]
      dsimp only [b]
      rw [add_halves, ENNReal.ofReal_toReal hηtop]

end BGW.Probability.Feller.PathLawConvergence
