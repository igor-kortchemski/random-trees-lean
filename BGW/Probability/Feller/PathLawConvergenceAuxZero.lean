/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Probability.Feller.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
import all BGW.Skorokhod.Basic

/-!
# Zero-horizon Feller path laws

Constant paths give a Lipschitz equivalence between a state and its deterministic zero-horizon
path. Initial Dirac laws therefore determine the compatible path laws.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ProbabilityTheory ZeroAtInfty

namespace BGW.Probability.Feller.PathLawConvergence

open BGW.Skorokhod

variable {E : Type*} [MetricSpace E]

private def constPath (x : E) : D 0 E := ⟨fun _ => x, IsCadlag.const⟩

private theorem lipschitz_constPath : LipschitzWith 1 (constPath (E := E)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change j1Dist (constPath x) (constPath y) ≤ 1 * dist x y
  rw [one_mul]
  calc
    j1Dist (constPath x) (constPath y) ≤
        j1Cost (constPath x) (constPath y) (OrderIso.refl _) :=
      j1Dist_le_cost _ _ _
    _ = dist x y := by
      simp [j1Cost, constPath]

variable [MeasurableSpace E] [BorelSpace E]

private theorem pathLaw_zero_eq_map_dirac {S : C0FellerSemigroup E}
    (P : HasFellerPathLaw S (T := 0)) (x : E) :
    P.pathLaw x = (diracProba x).map constPath := by
  let ev : D 0 E → E := fun p => p ⟨0, le_rfl, le_rfl⟩
  have hev : Measurable ev := measurable_eval_zero (E := E) le_rfl
  have hconst : Measurable (constPath (E := E)) := lipschitz_constPath.continuous.measurable
  have hleft (p : D 0 E) : constPath (ev p) = p := by
    apply Skorokhod.ext
    intro t
    exact congrArg (fun u : Set.Icc (0 : ℝ) 0 => p u)
      (Subsingleton.elim ⟨0, le_rfl, le_rfl⟩ t)
  apply Subtype.ext
  change (P.pathLaw x : Measure (D 0 E)) = Measure.map constPath (Measure.dirac x)
  calc
    (P.pathLaw x : Measure (D 0 E)) =
      Measure.map (constPath ∘ ev) (P.pathLaw x : Measure (D 0 E)) := by
      simp only [Function.comp_def, hleft]
      exact Measure.map_id.symm
    _ = Measure.map constPath (Measure.map ev (P.pathLaw x : Measure (D 0 E))) :=
      (Measure.map_map hconst hev).symm
    _ = Measure.map constPath (Measure.dirac x) := by rw [← P.start_law x]

private theorem tendsto_pathLaw_zero {S : ℕ → C0FellerSemigroup E}
    {Slimit : C0FellerSemigroup E}
    (P : ∀ n, HasFellerPathLaw (S n) (T := 0)) (Plimit : HasFellerPathLaw Slimit (T := 0))
    {x : ℕ → E} {xlimit : E} (hx : Tendsto x atTop (𝓝 xlimit)) :
    Tendsto (fun n => (P n).pathLaw (x n)) atTop (𝓝 (Plimit.pathLaw xlimit)) := by
  have hdirac : Tendsto (fun n => diracProba (x n)) atTop (𝓝 (diracProba xlimit)) :=
    continuous_diracProba.continuousAt.tendsto.comp hx
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hdirac
    (lipschitz_constPath (E := E)).continuous
  simpa only [pathLaw_zero_eq_map_dirac] using hmap

end BGW.Probability.Feller.PathLawConvergence
