/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Laminations.UniformlyEmbeddedTree
import all BGW.Laminations.UniformlyEmbeddedTreeAuxCoupling
import all BGW.Laminations.UniformlyEmbeddedTreeAuxJumps

/-!
# Implementation test: the matched-jump coupling at two jumps

A private implementation test of the shared matched-jump coupling used in the proof of
`tendsto_uniformlyEmbeddedTreeLaw`: on a two-jump fixture, the measurable jump selector matches
both macroscopic jumps, and the coupled law mixes the conditional corner laws. It reaches the
private coupling API through two `import all` edges (`UniformlyEmbeddedTreeAuxCoupling`,
`UniformlyEmbeddedTreeAuxJumps`); the public-law checks are in
`BGWTest/UniformlyEmbeddedTreeNarrow.lean` with ordinary imports.
-/

open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal BigOperators
open BGW BGW.Skorokhod BGW.StableTrees BGW.Combinatorics.NonCrossingTree
open scoped BGW.Laminations

namespace BGW.Laminations

noncomputable section

attribute [local instance] planeTreeMeasurableSpace

/-- The three-vertex plane path. -/
private abbrev path3 : PlaneTree := .node [.node [.node []]]

/-- The four-vertex plane path. -/
private abbrev path4 : PlaneTree := .node [.node [.node [.node []]]]

/-- The first matched index in the two-jump coupling fixture. -/
private def acceptanceTwoJumpLeft (k : ℕ) : Fin (k + 3) := ⟨1, by omega⟩

/-- The second matched index in the two-jump coupling fixture. -/
private def acceptanceTwoJumpRight (k : ℕ) : Fin (k + 3) := ⟨2, by omega⟩

/-- A correctly sized fixture: at stages `3` and `4`, DFS vertices `1` and `2` respectively have
outdegrees `2` or `3` and outdegree `2`, so both matched walk increments are positive. -/
private def acceptanceTwoJumpTree (k : ℕ) : PlaneTree :=
  if k = 0 then path3 else if k = 1 then path4 else
    .node [.node (.node [.node [], .node []] :: List.replicate (k - 2) (.node []))]

/-- The fixture has the declared sizes and two genuine matched jumps at stages `3` and `4`; the
second matched vertex is non-leaf at both stages. -/
private theorem acceptanceTwoJumpTree_geometry :
    (∀ k, (acceptanceTwoJumpTree k).size = k + 3) ∧
      (acceptanceTwoJumpTree 3).increments.getD (acceptanceTwoJumpLeft 3).1 0 = 1 ∧
      (acceptanceTwoJumpTree 3).increments.getD (acceptanceTwoJumpRight 3).1 0 = 1 ∧
      (acceptanceTwoJumpTree 4).increments.getD (acceptanceTwoJumpLeft 4).1 0 = 2 ∧
      (acceptanceTwoJumpTree 4).increments.getD (acceptanceTwoJumpRight 4).1 0 = 1 ∧
      (acceptanceTwoJumpTree 3).degrees.getD (acceptanceTwoJumpRight 3).1 0 = 2 ∧
      (acceptanceTwoJumpTree 4).degrees.getD (acceptanceTwoJumpRight 4).1 0 = 2 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide, by decide⟩
  intro k
  cases k with
  | zero => decide
  | succ k =>
    cases k with
    | zero => decide
    | succ k => simp [acceptanceTwoJumpTree, PlaneTree.size_node]; omega

/-- A plane path of size `k + 3` with no positive walk jumps. -/
private def acceptanceUnaryTree (k : ℕ) : PlaneTree :=
  Nat.rec (.node []) (fun _ t => .node [t]) (k + 2)

/-- The coupled input law gives equal mass to the two-jump and unary tree families. -/
private noncomputable def acceptanceCoupledLaw : Measure (D 1 ℝ × (ℕ → PlaneTree)) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac
    (stepPath (acceptanceTwoJumpTree 3).increments 1, acceptanceTwoJumpTree) +
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac (stepPath [] 1, acceptanceUnaryTree)

private theorem acceptanceTwoJump_degree_gt_one {k : ℕ} (hk : k = 3 ∨ k = 4)
    (i : Fin (k + 3)) :
    1 < (acceptanceTwoJumpTree k).degrees.getD i.1 0 ↔
      i = acceptanceTwoJumpLeft k ∨ i = acceptanceTwoJumpRight k := by
  rcases hk with rfl | rfl <;> fin_cases i <;> decide

private theorem acceptanceTwoJump_pos_iff {k : ℕ} (hk : k = 3 ∨ k = 4) (u : unitInterval) :
    0 < pathJump (stepPath (acceptanceTwoJumpTree k).increments 1) u ↔
      u = matchedVertexTime (acceptanceTwoJumpLeft k) ∨
        u = matchedVertexTime (acceptanceTwoJumpRight k) := by
  have hs := acceptanceTwoJumpTree_geometry.1 k
  have hp (i : Fin (k + 3)) :
      0 < pathJump (stepPath (acceptanceTwoJumpTree k).increments 1) (matchedVertexTime i) ↔
        i = acceptanceTwoJumpLeft k ∨ i = acceptanceTwoJumpRight k := by
    rw [stepPath_jump_at_matchedVertexTime (acceptanceTwoJumpTree k) hs, div_one, sub_pos]
    exact_mod_cast acceptanceTwoJump_degree_gt_one hk i
  constructor
  · intro hu
    obtain ⟨i, hi⟩ := exists_matchedVertexTime_of_jump
      ((acceptanceTwoJumpTree k).length_increments.trans hs) (by omega) hu
    rw [← hi]
    have hiPos : 0 < pathJump (stepPath (acceptanceTwoJumpTree k).increments 1)
        (matchedVertexTime i) := by rwa [hi]
    rcases (hp i).mp hiPos with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact (hp _).mpr (Or.inl rfl)
    · exact (hp _).mpr (Or.inr rfl)

private theorem acceptanceUnaryTree_no_gridJump {k : ℕ} (hk : k = 3 ∨ k = 4)
    (i : Fin (k + 3)) :
    pathJump (stepPath (acceptanceUnaryTree k).increments 1) (matchedVertexTime i) ≤ 0 := by
  have hsize : (acceptanceUnaryTree k).size = k + 3 := by
    rcases hk with rfl | rfl <;> decide
  rw [stepPath_jump_at_matchedVertexTime (acceptanceUnaryTree k) hsize, div_one, sub_nonpos]
  have hdegree : (acceptanceUnaryTree k).degrees.getD i.1 0 ≤ 1 := by
    rcases hk with rfl | rfl <;> fin_cases i <;> decide
  exact_mod_cast hdegree

/-- At stages `3` and `4`, the actual path selector reuses the two jump uniforms and leaves
other coordinates fresh. Removing either the limit jumps or the walk jumps removes the matches.
The coupled corner law has two distinct walk atoms and the correct conditional corner laws. -/
private theorem matchedJumpCoupling_two_jumps (U : ℕ → unitInterval)
    (V : (k : ℕ) → Fin (k + 3) → unitInterval) :
    let Z := stepPath (acceptanceTwoJumpTree 3).increments 1
    let w := fun k => stepPath (acceptanceTwoJumpTree k).increments 1
    let w' := fun k => stepPath (acceptanceUnaryTree k).increments 1
    let M := matchedJumpSelection (q := fun k => k + 3)
    IsProbabilityMeasure acceptanceCoupledLaw ∧
    ∃ r s : ℕ, r ≠ s ∧
      IsEnumeratedPositiveJump Z r ∧
      unitJumpTimeCover r Z = matchedVertexTime (acceptanceTwoJumpLeft 3) ∧
      IsEnumeratedPositiveJump Z s ∧
      unitJumpTimeCover s Z = matchedVertexTime (acceptanceTwoJumpRight 3) ∧
      ∀ k, k = 3 ∨ k = 4 →
        M (Z, w) r k = some (acceptanceTwoJumpLeft k) ∧
        M (Z, w) s k = some (acceptanceTwoJumpRight k) ∧
        (∀ a, M (stepPath [] 1, w) a k = none ∧ M (Z, w') a k = none) ∧
        matchedCornerTimes (M (Z, w)) U V k (acceptanceTwoJumpLeft k) = U r ∧
        matchedCornerTimes (M (Z, w)) U V k (acceptanceTwoJumpRight k) = U s ∧
        (∀ j, j ≠ acceptanceTwoJumpLeft k → j ≠ acceptanceTwoJumpRight k →
          matchedCornerTimes (M (Z, w)) U V k j = V k j) ∧
        w k ≠ w' k ∧
        (acceptanceCoupledLaw.prod (matchedJumpUniformLaw (fun k => k + 3))).map (fun p =>
          let walks := fun m => stepPath (p.1.2 m).increments 1
          (walks k, quantileCorners (p.1.2 k)
            (matchedCornerTimes (M (p.1.1, walks)) p.2.1 p.2.2 k))) =
          (2 : ℝ≥0∞)⁻¹ • ((uniformLeftCornerLaw (acceptanceTwoJumpTree k) (k + 3)).map
            (fun corners => (w k, corners))) +
          (2 : ℝ≥0∞)⁻¹ • ((uniformLeftCornerLaw (acceptanceUnaryTree k) (k + 3)).map
            (fun corners => (w' k, corners))) := by
  classical
  let Z := stepPath (acceptanceTwoJumpTree 3).increments 1
  let w := fun k => stepPath (acceptanceTwoJumpTree k).increments 1
  let w' := fun k => stepPath (acceptanceUnaryTree k).increments 1
  let M := matchedJumpSelection (q := fun k => k + 3)
  let L := acceptanceTwoJumpLeft
  let R := acceptanceTwoJumpRight
  let u := matchedVertexTime (L 3)
  let v := matchedVertexTime (R 3)
  have huv : u ≠ v := fun h => (by decide : L 3 ≠ R 3) (matchedVertexTime_injective h)
  have hupos : 0 < pathJump Z u := (acceptanceTwoJump_pos_iff (Or.inl rfl) _).mpr (Or.inl rfl)
  have hvpos : 0 < pathJump Z v := (acceptanceTwoJump_pos_iff (Or.inl rfl) _).mpr (Or.inr rfl)
  have huone : pathJump Z u = 1 := by
    rw [show Z = stepPath (acceptanceTwoJumpTree 3).increments 1 from rfl,
      show u = matchedVertexTime (L 3) from rfl,
      stepPath_jump_at_matchedVertexTime _ (acceptanceTwoJumpTree_geometry.1 3)]
    norm_num [L, acceptanceTwoJumpLeft, acceptanceTwoJumpTree, PlaneTree.degrees_node]
  have hvone : pathJump Z v = 1 := by
    rw [show Z = stepPath (acceptanceTwoJumpTree 3).increments 1 from rfl,
      show v = matchedVertexTime (R 3) from rfl,
      stepPath_jump_at_matchedVertexTime _ (acceptanceTwoJumpTree_geometry.1 3),
      acceptanceTwoJumpTree_geometry.2.2.2.2.2.1]
    norm_num
  have hu_lt : u < 1 := by
    change (u : ℝ) < ((1 : unitInterval) : ℝ)
    norm_num [u, L, matchedVertexTime, acceptanceTwoJumpLeft]
  have hv_lt : v < 1 := by
    change (v : ℝ) < ((1 : unitInterval) : ℝ)
    norm_num [v, R, matchedVertexTime, acceptanceTwoJumpRight]
  obtain ⟨r, ⟨hr, hru⟩, hruniq⟩ := existsUnique_enumeratedJump Z u
    (matchedVertexTime_pos _) hu_lt hupos
  obtain ⟨s, ⟨hs, hsv⟩, hsuniq⟩ := existsUnique_enumeratedJump Z v
    (matchedVertexTime_pos _) hv_lt hvpos
  have hrs : r ≠ s := fun h =>
    huv (hru.symm.trans ((congrArg (fun m => unitJumpTimeCover m Z) h).trans hsv))
  have honly (m : ℕ) (hm : IsEnumeratedPositiveJump Z m) : m = r ∨ m = s := by
    have hz := hm.2.2.1
    rcases (acceptanceTwoJump_pos_iff (Or.inl rfl) _).mp hz with h | h
    · exact Or.inl (hruniq m ⟨hm, h⟩)
    · exact Or.inr (hsuniq m ⟨hm, h⟩)
  have hP : IsProbabilityMeasure acceptanceCoupledLaw := by
    constructor
    simp only [acceptanceCoupledLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    simpa only [one_div] using (ENNReal.add_halves (1 : ℝ≥0∞))
  refine ⟨hP, r, s, hrs, hr, hru, hs, hsv, ?_⟩
  intro k hk
  have heligible (j : Fin (k + 3)) :
      (1 : ℝ) / 2 < pathJump (w k) (matchedVertexTime j) ↔ j = L k ∨ j = R k := by
    rw [show w k = stepPath (acceptanceTwoJumpTree k).increments 1 from rfl,
      stepPath_jump_at_matchedVertexTime _ (acceptanceTwoJumpTree_geometry.1 k), div_one,
      ← acceptanceTwoJump_degree_gt_one hk]
    have h₀ : ∀ n : ℕ, (1 : ℝ) / 2 < (n : ℝ) - 1 ↔ 1 < n := by
      intro n
      constructor
      · intro hn
        exact_mod_cast (show (1 : ℝ) < n by linarith)
      · intro hn
        have h₂ : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        linarith
    exact h₀ _
  have hL : dist (matchedVertexTime (L k)) u < dist (matchedVertexTime (R k)) u := by
    rcases hk with rfl | rfl <;>
      norm_num [Subtype.dist_eq, Real.dist_eq, matchedVertexTime,
        u, L, R, acceptanceTwoJumpLeft, acceptanceTwoJumpRight]
  have hR : dist (matchedVertexTime (R k)) v < dist (matchedVertexTime (L k)) v := by
    rcases hk with rfl | rfl <;>
      norm_num [Subtype.dist_eq, Real.dist_eq, matchedVertexTime,
        v, L, R, acceptanceTwoJumpLeft, acceptanceTwoJumpRight]
  have hnr : nearestJumpCandidate Z (w k) r = some (L k) := by
    apply (nearestJumpCandidate_eq_some_iff Z (w k) r (L k)).mpr
    dsimp only
    rw [hru, huone]
    refine ⟨hr, ⟨(heligible _).mpr (Or.inl rfl), ?_⟩, ?_⟩
    · intro j hj
      rcases (heligible j).mp hj with rfl | rfl
      · exact le_rfl
      · exact hL.le
    · rintro j hj ⟨he, hnear⟩
      rcases (heligible j).mp he with rfl | rfl
      · exact (lt_irrefl _) hj
      · exact hL.not_ge (hnear _ ((heligible _).mpr (Or.inl rfl)))
  have hns : nearestJumpCandidate Z (w k) s = some (R k) := by
    apply (nearestJumpCandidate_eq_some_iff Z (w k) s (R k)).mpr
    dsimp only
    rw [hsv, hvone]
    refine ⟨hs, ⟨(heligible _).mpr (Or.inr rfl), ?_⟩, ?_⟩
    · intro j hj
      rcases (heligible j).mp hj with rfl | rfl
      · exact hR.le
      · exact le_rfl
    · rintro j hj ⟨he, hnear⟩
      rcases (heligible j).mp he with rfl | rfl
      · exact hR.not_ge (hnear _ ((heligible _).mpr (Or.inr rfl)))
      · exact (lt_irrefl _) hj
  have hLR : L k ≠ R k := by
    intro h
    have heq := congrArg Fin.val h
    change 1 = 2 at heq
    omega
  have hMr : M (Z, w) r k = some (L k) := by
    apply (matchedJumpSelection_eq_some_iff (q := fun k => k + 3) (Z, w) r k (L k)).mpr
    refine ⟨hnr, ?_⟩
    intro m hm h
    rcases honly m ((nearestJumpCandidate_eq_some_iff Z (w k) m (L k)).mp h).1 with rfl | rfl
    · exact (lt_irrefl _) hm
    · rw [hns] at h
      exact hLR (Option.some.inj h).symm
  have hMs : M (Z, w) s k = some (R k) := by
    apply (matchedJumpSelection_eq_some_iff (q := fun k => k + 3) (Z, w) s k (R k)).mpr
    refine ⟨hns, ?_⟩
    intro m hm h
    rcases honly m ((nearestJumpCandidate_eq_some_iff Z (w k) m (R k)).mp h).1 with rfl | rfl
    · rw [hnr] at h
      exact hLR (Option.some.inj h)
    · exact (lt_irrefl _) hm
  have hzero (x : unitInterval) : pathJump (stepPath [] 1) x = 0 := by
    have hfun : (fun t => stepPath [] 1 t) = fun _ : unitInterval => (0 : ℝ) := by
      funext t
      change ((([] : List ℤ).take _).sum : ℝ) / 1 = 0
      simp
    change ((fun t => stepPath [] 1 t) x) - Function.leftLim (fun t => stepPath [] 1 t) x = 0
    have hconst : Continuous (fun _ : unitInterval => (0 : ℝ)) := continuous_const
    rw [hfun, hconst.continuousAt.continuousWithinAt.leftLim_eq, sub_self]
  have hrem (m : ℕ) : M (stepPath [] 1, w) m k = none ∧ M (Z, w') m k = none := by
    constructor
    · cases h : M (stepPath [] 1, w) m k with
      | none => rfl
      | some j =>
        have hN := ((matchedJumpSelection_eq_some_iff (q := fun k => k + 3)
          (stepPath [] 1, w) m k j).mp h).1
        have hh := ((nearestJumpCandidate_eq_some_iff (stepPath [] 1) (w k) m j).mp hN).1
        exact (hh.2.2.1.ne' (hzero _)).elim
    · cases h : M (Z, w') m k with
      | none => rfl
      | some j =>
        have hN := ((matchedJumpSelection_eq_some_iff (q := fun k => k + 3)
          (Z, w') m k j).mp h).1
        obtain ⟨hm, ⟨hj, -⟩, -⟩ := (nearestJumpCandidate_eq_some_iff Z (w' k) m j).mp hN
        exact (not_lt_of_ge (acceptanceUnaryTree_no_gridJump hk j)
          ((half_pos hm.2.2.1).trans hj)).elim
  have htime (j : Fin (k + 3)) (m : ℕ) (hm : M (Z, w) m k = some j) :
      matchedCornerTimes (M (Z, w)) U V k j = U m := by
    have he : ∃ a, M (Z, w) a k = some j := ⟨m, hm⟩
    have huniq : he.choose = m :=
      matchedJumpSelection_inj (q := fun k => k + 3) (Z, w) k _ _ _ he.choose_spec hm
    simp [matchedCornerTimes, he, huniq]
  have hfresh (j : Fin (k + 3)) (hjl : j ≠ L k) (hjr : j ≠ R k) :
      matchedCornerTimes (M (Z, w)) U V k j = V k j := by
    have hn : ¬ ∃ m, M (Z, w) m k = some j := by
      rintro ⟨m, hm⟩
      have hN := ((matchedJumpSelection_eq_some_iff (q := fun k => k + 3) (Z, w) m k j).mp hm).1
      rcases honly m ((nearestJumpCandidate_eq_some_iff Z (w k) m j).mp hN).1 with rfl | rfl
      · rw [hMr] at hm
        exact hjl (Option.some.inj hm).symm
      · rw [hMs] at hm
        exact hjr (Option.some.inj hm).symm
    simp [matchedCornerTimes, hn]
  have hwalk : w k ≠ w' k := by
    intro heq
    have hpos := (acceptanceTwoJump_pos_iff hk (matchedVertexTime (L k))).mpr (Or.inl rfl)
    change 0 < pathJump (w k) (matchedVertexTime (L k)) at hpos
    rw [heq] at hpos
    exact (not_lt_of_ge (acceptanceUnaryTree_no_gridJump hk (L k))) hpos
  refine ⟨hMr, hMs, hrem, htime _ _ hMr, htime _ _ hMs, hfresh, hwalk, ?_⟩
  let _ : IsProbabilityMeasure acceptanceCoupledLaw := hP
  rw [map_matchedCornerTimes_walk_quantileCorners (q := fun k => k + 3)
    acceptanceCoupledLaw (fun _ => 1) k]
  let evalTree : D 1 ℝ × (ℕ → PlaneTree) → PlaneTree := fun p => p.2 k
  let kernel (t : PlaneTree) := (uniformLeftCornerLaw t (k + 3)).map
    (fun c => (stepPath t.increments 1, c))
  have hE : Measurable evalTree := (measurable_pi_apply k).comp measurable_snd
  have hK : Measurable kernel := measurable_from_top
  change (acceptanceCoupledLaw.map evalTree).bind kernel = _
  ext1 A hA
  rw [Measure.bind_apply hA hK.aemeasurable, acceptanceCoupledLaw,
    Measure.map_add _ _ hE, Measure.map_smul _ hE.aemeasurable,
    Measure.map_smul _ hE.aemeasurable, Measure.map_dirac' hE, Measure.map_dirac' hE,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (f := fun t => kernel t A) ((Measure.measurable_coe hA).comp hK),
    lintegral_dirac' _ (f := fun t => kernel t A) ((Measure.measurable_coe hA).comp hK)]
  simp [kernel, evalTree, Measure.add_apply, Measure.smul_apply, smul_eq_mul]

end

end BGW.Laminations
