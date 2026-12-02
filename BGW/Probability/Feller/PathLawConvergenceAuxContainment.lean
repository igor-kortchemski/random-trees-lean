/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Probability.Feller.PathLawConvergenceAuxCore
import all BGW.Probability.Feller.PathLawConvergenceAuxControl
import all BGW.Probability.Feller.PathLawConvergenceAuxGrid
import BGW.Skorokhod.StepApprox
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.UrysohnsLemma

/-!
# Compact containment for converging Feller semigroups

A finite-grid exit bound for the terminal cutoff extends to every time by right continuity.
-/

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty CompactlySupported

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {T : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem bound_all_exits_of_bound_finite (hT : 0 ≤ T) (K : Set E)
    (hK : IsClosed K) (μ : Measure (D T E)) {b : ℝ≥0∞}
    (hbound : ∀ (l : List (Icc (0 : ℝ) T)), l.Pairwise (· ≤ ·) →
      μ {p | ∃ s ∈ l, p s ∉ K} ≤ b) :
    μ {p | ∃ s, p s ∉ K} ≤ b := by
  classical
  let Q := Option {q : ℚ // (q : ℝ) ∈ Icc (0 : ℝ) T}
  let time : Q → Icc (0 : ℝ) T
    | none => ⟨T, hT, le_rfl⟩
    | some q => ⟨q.1, q.2⟩
  let A (F : Finset Q) : Set (D T E) := {p | ∃ q ∈ F, p (time q) ∉ K}
  have hA : Monotone A := fun _ _ h _ ⟨q, hq, hp⟩ => ⟨q, h hq, hp⟩
  have hsub : {p : D T E | ∃ s, p s ∉ K} ⊆ ⋃ F, A F := by
    rintro p ⟨s, hs⟩
    suffices ∃ q, p (time q) ∉ K by
      obtain ⟨q, hq⟩ := this
      exact mem_iUnion.mpr ⟨{q}, ⟨q, Finset.mem_singleton_self _, hq⟩⟩
    by_cases htop : (s : ℝ) = T
    · exact ⟨none, by rwa [show time none = s from Subtype.ext htop.symm]⟩
    · have ht : (s : ℝ) < T := lt_of_le_of_ne s.2.2 htop
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl (p s) hs
      obtain ⟨δ, hδ, hosci⟩ := exists_right_oscillation p s hε
      obtain ⟨q, hsq, hq⟩ := exists_rat_btwn
        (show (s : ℝ) < min T ((s : ℝ) + δ) by exact lt_min ht (lt_add_of_pos_right _ hδ))
      have hqT : (q : ℝ) ∈ Icc (0 : ℝ) T :=
        ⟨s.2.1.trans hsq.le, hq.le.trans (min_le_left _ _)⟩
      refine ⟨some ⟨q, hqT⟩, hball ?_⟩
      exact hosci ⟨q, hqT⟩ hsq.le (hq.trans_le (min_le_right _ _))
  refine (measure_mono hsub).trans ?_
  rw [hA.measure_iUnion]
  apply iSup_le
  intro F
  let l := (F.image time).sort
  apply (measure_mono ?_).trans (hbound l (Finset.pairwise_sort _ _))
  rintro p ⟨q, hq, hp⟩
  exact ⟨time q, (Finset.mem_sort _).mpr (Finset.mem_image_of_mem _ hq), hp⟩

variable [TopologicalSpace.SeparableSpace E] [LocallyCompactSpace E]

private theorem eventually_compact_containment
    (S : ℕ → C0FellerSemigroup E) (Slimit : C0FellerSemigroup E)
    (P : ∀ n, HasFellerPathLaw (S n) (T := T)) (Plimit : HasFellerPathLaw Slimit (T := T))
    (hS : StrongC0ConvergenceOnCompactTime S Slimit) {x : ℕ → E} {xlimit : E}
    (hx : Tendsto x atTop (𝓝 xlimit)) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set E, IsCompact K ∧ ∀ᶠ n in atTop,
      ((P n).pathLaw (x n) : Measure (D T E)) {p | ∃ t, p t ∉ K} ≤ ENNReal.ofReal η := by
  let t : Icc (0 : ℝ) T := ⟨T, Plimit.horizon_nonneg, le_rfl⟩
  obtain ⟨g, hg, hint⟩ := exists_terminal_cutoff Slimit Plimit xlimit (half_pos hη)
  obtain ⟨K₀, hK₀, hsmall⟩ := compact_uniform_tail S Slimit hS g T.toNNReal
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨f, hf₁, _, hfcomp, hf⟩ := exists_continuous_one_zero_of_isCompact hK₀
    isClosed_empty (disjoint_empty _)
  let fc : C_c(E, ℝ) := ⟨f, hfcomp⟩
  let q : C₀(E, ℝ) := fc
  let K := tsupport (fc : E → ℝ)
  have hq0 (y : E) (hy : y ∉ K) : q y = 0 := image_eq_zero_of_notMem_tsupport hy
  refine ⟨K, hfcomp, ?_⟩
  filter_upwards [(tendsto_op_eval S Slimit hS hx T.toNNReal g).eventually (lt_mem_nhds hint),
    hsmall] with n hn htail
  apply bound_all_exits_of_bound_finite Plimit.horizon_nonneg K (isClosed_tsupport _) _
  intro l hl
  have hhalf (s : Icc (0 : ℝ) T) (_ : s ≤ t) (y : E) (hy : q y < 1) :
      (S n).op (t.1.toNNReal - s.1.toNNReal) g y ≤ 1 / 2 := by
    have hyK : y ∉ K₀ := fun h => (ne_of_lt hy) (hf₁ h)
    exact (le_abs_self _).trans
      (htail _ (tsub_le_self) y hyK).le
  have hterminal : (∫ p, g (p t) ∂((P n).pathLaw (x n) : Measure (D T E))) =
      (S n).op T.toNNReal g (x n) := by
    simpa [t, List.zip] using
      (fellerMarkovCompatible_iff_cylinders (S n) (P n).pathLaw).mp
        (P n).markov (x n) [t] [g] rfl (by simp)
  have hb := finite_grid_exit_le (S n) (P n) (x n) g q hg hf K (isClosed_tsupport _) hq0 t
    hhalf l hl (fun s _ => s.2.2)
  rw [hterminal] at hb
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hη.le).mpr
  change ((P n).pathLaw (x n) : Measure (D T E)).real {p | ∃ s ∈ l, p s ∉ K} ≤ η
  linarith

end BGW.Probability.Feller.PathLawConvergence
