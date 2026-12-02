/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import all BGW.Laminations.NoncrossingTreeCodingAuxJumpGrid
import BGW.Skorokhod.JumpEnumeration
import BGW.Laminations.CadlagApproximation

/-!
# Measurable matching of walk jumps

Match an enumerated limit jump to a walk index using path data alone. Jump
alignment controls the limiting behavior of this measurable choice.
-/

open Set Filter Topology MeasureTheory
open BGW BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

/-- The first cover index of an interior positive jump. This is the index used by
`seqJumpLabelling` in the label law for [KortchemskiMarzouk2015]. -/
private def IsEnumeratedPositiveJump (Z : D 1 ℝ) (r : ℕ) : Prop :=
  let u := unitJumpTimeCover r Z
  0 < u ∧ u < 1 ∧ 0 < pathJump Z u ∧ ∀ m < r, unitJumpTimeCover m Z ≠ u

/-- The walk jump time of the vertex with depth-first index `i`. -/
private def matchedVertexTime {n : ℕ} (i : Fin n) : unitInterval :=
  ⟨((i.1 : ℝ) + 1) / n, by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    exact ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩⟩

open scoped Classical in
/-- Among walk jumps above half the limit jump height, take the nearest in time, breaking
ties by depth-first index. -/
private noncomputable def nearestJumpCandidate {n : ℕ} (Z w : D 1 ℝ) (r : ℕ) :
    Option (Fin n) :=
  let u := unitJumpTimeCover r Z
  let eligible := (Finset.univ : Finset (Fin n)).filter
    (fun i => pathJump Z u / 2 < pathJump w (matchedVertexTime i))
  let nearest := eligible.filter (fun i =>
    ∀ j ∈ eligible, dist (matchedVertexTime i) u ≤ dist (matchedVertexTime j) u)
  if h : IsEnumeratedPositiveJump Z r ∧ nearest.Nonempty then some (nearest.min' h.2) else none

open scoped Classical in
/-- Match each enumerated jump to its nearest eligible vertex when no earlier jump has the
same candidate. -/
private noncomputable def matchedJumpSelection {q : ℕ → ℕ}
    (p : D 1 ℝ × ((k : ℕ) → D 1 ℝ)) (r k : ℕ) : Option (Fin (q k)) :=
  match nearestJumpCandidate p.1 (p.2 k) r with
  | none => none
  | some i =>
    if ∃ m < r, nearestJumpCandidate p.1 (p.2 k) m = some i then none else some i

private theorem measurable_coverJump (r : ℕ) :
    Measurable (fun Z : D 1 ℝ => pathJump Z (unitJumpTimeCover r Z)) := by
  have h := measurable_id.prodMk (unitJumpTimeCover_spec.1 r)
  exact (measurable_eval₂.comp h).sub (measurable_unitLeftLim.comp h)

private theorem measurableSet_isEnumeratedPositiveJump (r : ℕ) :
    MeasurableSet {Z | IsEnumeratedPositiveJump Z r} := by
  have hu := unitJumpTimeCover_spec.1 r
  have hnew : MeasurableSet {Z : D 1 ℝ |
      ∀ m < r, unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} := by
    rw [show {Z : D 1 ℝ | ∀ m < r, unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} =
        ⋂ m : ℕ, {Z | m < r → unitJumpTimeCover m Z ≠ unitJumpTimeCover r Z} by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]]
    apply MeasurableSet.iInter
    intro m
    by_cases hm : m < r
    · simp only [hm, true_implies]
      change MeasurableSet ({Z | unitJumpTimeCover m Z = unitJumpTimeCover r Z}ᶜ)
      exact (measurableSet_eq_fun (unitJumpTimeCover_spec.1 m) hu).compl
    · simp [hm]
  exact (measurableSet_lt measurable_const hu).inter
    ((measurableSet_lt hu measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_coverJump r)).inter hnew))

private theorem existsUnique_enumeratedJump (Z : D 1 ℝ) (s : unitInterval)
    (hs₀ : 0 < s) (hs₁ : s < 1) (hs : 0 < pathJump Z s) :
    ∃! r, IsEnumeratedPositiveJump Z r ∧ unitJumpTimeCover r Z = s := by
  classical
  have hex := unitJumpTimeCover_spec.2 Z s (sub_pos.mp hs).ne'
  let r := Nat.find hex
  have hr : unitJumpTimeCover r Z = s := Nat.find_spec hex
  refine ⟨r, ⟨?_, hr⟩, ?_⟩
  · unfold IsEnumeratedPositiveJump
    rw [hr]
    exact ⟨hs₀, hs₁, hs, fun m hm h => Nat.find_min hex hm h⟩
  · rintro m ⟨hm, hms⟩
    have hrm := Nat.find_min' hex hms
    refine le_antisymm ?_ hrm
    by_contra! hrm'
    exact hm.2.2.2 r hrm' (hr.trans hms.symm)

private theorem nearestJumpCandidate_eq_some_iff {n : ℕ} (Z w : D 1 ℝ)
    (r : ℕ) (i : Fin n) :
    nearestJumpCandidate Z w r = some i ↔
      let u := unitJumpTimeCover r Z
      let eligible (j : Fin n) := pathJump Z u / 2 < pathJump w (matchedVertexTime j)
      let nearest (j : Fin n) := eligible j ∧
        ∀ m, eligible m → dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u
      IsEnumeratedPositiveJump Z r ∧ nearest i ∧ ∀ j < i, ¬ nearest j := by
  classical
  let u := unitJumpTimeCover r Z
  let eligible (j : Fin n) := pathJump Z u / 2 < pathJump w (matchedVertexTime j)
  let nearest (j : Fin n) := eligible j ∧
    ∀ m, eligible m → dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u
  let E := (Finset.univ : Finset (Fin n)).filter eligible
  let S := E.filter (fun j =>
    ∀ m ∈ E, dist (matchedVertexTime j) u ≤ dist (matchedVertexTime m) u)
  have hS (j : Fin n) : j ∈ S ↔ nearest j := by simp [S, E, nearest]
  change (if h : IsEnumeratedPositiveJump Z r ∧ S.Nonempty then
    some (S.min' h.2) else none) = some i ↔
      IsEnumeratedPositiveJump Z r ∧ nearest i ∧ ∀ j < i, ¬ nearest j
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨h.1, (hS _).mp (S.min'_mem h.2), fun j hj hj' =>
        hj.not_ge (S.min'_le j ((hS j).mpr hj'))⟩
    · rintro ⟨_, hi, hleast⟩
      apply le_antisymm (S.min'_le i ((hS i).mpr hi))
      exact le_of_not_gt (fun hlt => hleast _ hlt ((hS _).mp (S.min'_mem h.2)))
  · constructor
    · simp
    · rintro ⟨hr, hi, -⟩
      exact (h ⟨hr, ⟨i, (hS i).mpr hi⟩⟩).elim

private theorem measurableSet_nearestJumpCandidate_eq_some {n : ℕ} (r : ℕ) (i : Fin n) :
    MeasurableSet {p : D 1 ℝ × D 1 ℝ | nearestJumpCandidate p.1 p.2 r = some i} := by
  let u (p : D 1 ℝ × D 1 ℝ) := unitJumpTimeCover r p.1
  let eligible (j : Fin n) (p : D 1 ℝ × D 1 ℝ) :=
    pathJump p.1 (u p) / 2 < pathJump p.2 (matchedVertexTime j)
  let nearest (j : Fin n) (p : D 1 ℝ × D 1 ℝ) := eligible j p ∧
    ∀ m, eligible m p → dist (matchedVertexTime j) (u p) ≤ dist (matchedVertexTime m) (u p)
  have hu : Measurable u := (unitJumpTimeCover_spec.1 r).comp measurable_fst
  have he (j : Fin n) : MeasurableSet {p | eligible j p} :=
    measurableSet_lt ((measurable_coverJump r).comp measurable_fst |>.div_const 2)
      (((measurable_eval (matchedVertexTime j)).sub (measurable_leftLim_eval _)).comp
        measurable_snd)
  have hd (j : Fin n) : Measurable (fun p => dist (matchedVertexTime j) (u p)) :=
    measurable_const.dist hu
  have hn (j : Fin n) : MeasurableSet {p | nearest j p} := by
    rw [show {p | nearest j p} = {p | eligible j p} ∩
        ⋂ m, ({p | eligible m p}ᶜ ∪
          {p | dist (matchedVertexTime j) (u p) ≤ dist (matchedVertexTime m) (u p)}) by
      ext p
      simp only [nearest, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union,
        Set.mem_compl_iff]
      refine and_congr_right fun _ => forall_congr' fun m => ?_
      by_cases hm : eligible m p <;> simp [hm]]
    exact (he j).inter (MeasurableSet.iInter fun m =>
      (he m).compl.union (measurableSet_le (hd j) (hd m)))
  rw [show {p : D 1 ℝ × D 1 ℝ | nearestJumpCandidate p.1 p.2 r = some i} =
      {p | IsEnumeratedPositiveJump p.1 r} ∩ ({p | nearest i p} ∩
        ⋂ j, {p | j < i → ¬ nearest j p}) by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact nearestJumpCandidate_eq_some_iff p.1 p.2 r i]
  refine (measurable_fst (measurableSet_isEnumeratedPositiveJump r)).inter
    ((hn i).inter (MeasurableSet.iInter fun j => ?_))
  by_cases hj : j < i
  · simp only [hj, true_implies]
    change MeasurableSet ({p | nearest j p}ᶜ)
    exact (hn j).compl
  · simp [hj]

private theorem matchedJumpSelection_eq_some_iff {q : ℕ → ℕ}
    (p : D 1 ℝ × (ℕ → D 1 ℝ)) (r k : ℕ) (j : Fin (q k)) :
    matchedJumpSelection (q := q) p r k = some j ↔
      nearestJumpCandidate p.1 (p.2 k) r = some j ∧
        ∀ m < r, nearestJumpCandidate p.1 (p.2 k) m ≠ some j := by
  cases h : nearestJumpCandidate p.1 (p.2 k) r with
  | none => simp [matchedJumpSelection, h]
  | some i =>
    by_cases hij : i = j
    · subst i
      simp [matchedJumpSelection, h, not_exists, not_and]
    · simp [matchedJumpSelection, h, hij]

private theorem measurable_matchedJumpSelection (q : ℕ → ℕ) (r k : ℕ) :
    @Measurable _ _ _ (⊤ : MeasurableSpace (Option (Fin (q k))))
      (fun p => matchedJumpSelection (q := q) p r k) := by
  let f := fun p => matchedJumpSelection (q := q) p r k
  let proj : D 1 ℝ × (ℕ → D 1 ℝ) → D 1 ℝ × D 1 ℝ := fun p => (p.1, p.2 k)
  have hproj : Measurable proj :=
    measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
  have h (m : ℕ) (j : Fin (q k)) : MeasurableSet
      {p : D 1 ℝ × (ℕ → D 1 ℝ) | nearestJumpCandidate p.1 (p.2 k) m = some j} := by
    change MeasurableSet (proj ⁻¹' {p | nearestJumpCandidate p.1 p.2 m = some j})
    exact hproj (measurableSet_nearestJumpCandidate_eq_some m j)
  have hs (j : Fin (q k)) : MeasurableSet {p | f p = some j} := by
    rw [show {p | f p = some j} = {p | nearestJumpCandidate p.1 (p.2 k) r = some j} ∩
        ⋂ m : ℕ, {p | m < r → nearestJumpCandidate p.1 (p.2 k) m ≠ some j} by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, f]
      exact matchedJumpSelection_eq_some_iff p r k j]
    refine (h r j).inter (MeasurableSet.iInter fun m => ?_)
    by_cases hm : m < r
    · simp only [hm, true_implies]
      change MeasurableSet
        ({p : D 1 ℝ × (ℕ → D 1 ℝ) | nearestJumpCandidate p.1 (p.2 k) m = some j}ᶜ)
      exact (h m j).compl
    · simp [hm]
  refine @measurable_to_countable' (Option (Fin (q k))) (D 1 ℝ × (ℕ → D 1 ℝ))
    ⊤ inferInstance inferInstance f ?_
  intro j
  cases j with
  | some j => exact hs j
  | none =>
    rw [show f ⁻¹' ({none} : Set (Option (Fin (q k)))) =
        (⋃ i : Fin (q k), {p | f p = some i})ᶜ by
      ext p
      cases h : f p <;> simp [h]]
    exact (MeasurableSet.iUnion hs).compl

private theorem matchedJumpSelection_inj {q : ℕ → ℕ}
    (p : D 1 ℝ × (ℕ → D 1 ℝ)) (k r r' : ℕ) (j : Fin (q k))
    (hr : matchedJumpSelection (q := q) p r k = some j)
    (hr' : matchedJumpSelection (q := q) p r' k = some j) : r = r' := by
  obtain ⟨hr, hn⟩ := (matchedJumpSelection_eq_some_iff p r k j).mp hr
  obtain ⟨hr', hn'⟩ := (matchedJumpSelection_eq_some_iff p r' k j).mp hr'
  exact le_antisymm (le_of_not_gt fun h => hn r' h hr')
    (le_of_not_gt fun h => hn' r h hr)

private theorem matchedVertexTime_pos {n : ℕ} (i : Fin n) : 0 < matchedVertexTime i :=
  walkVertexTime_pos i

private theorem matchedVertexTime_injective {n : ℕ} :
    Function.Injective (matchedVertexTime (n := n)) :=
  walkVertexTime_injective

private theorem exists_matchedVertexTime_of_jump {x : List ℤ} {n : ℕ} (hx : x.length = n)
    (hn : 0 < n) {B : ℝ} {u : unitInterval} (hu : 0 < pathJump (stepPath x B) u) :
    ∃ i : Fin n, matchedVertexTime i = u :=
  exists_walkVertexTime_of_jump hx hn hu

private theorem stepPath_jump_at_matchedVertexTime (t : PlaneTree) {n : ℕ}
    (ht : t.size = n) (B : ℝ) (i : Fin n) :
    pathJump (stepPath t.increments B) (matchedVertexTime i) =
      ((t.degrees.getD i.1 0 : ℝ) - 1) / B :=
  stepPath_jump_at_walkVertexTime t ht B i

private theorem eventually_nearestJumpCandidate_of_alignment
    {q : ℕ → ℕ} (Z : D 1 ℝ) (t : ℕ → PlaneTree) (B : ℕ → ℝ)
    (ht : ∀ k, (t k).size = q k) (σ : ℕ → TimeChange 1)
    (hσ : JumpAligned (fun k => stepPath (t k).increments (B k)) Z σ)
    (r : ℕ) (hr : IsEnumeratedPositiveJump Z r) :
    let u := unitJumpTimeCover r Z
    ∃ i : (k : ℕ) → Fin (q k),
      (∀ᶠ k in atTop, matchedVertexTime (i k) = σ k u) ∧
      ∀ᶠ k in atTop,
        nearestJumpCandidate Z (stepPath (t k).increments (B k)) r = some (i k) := by
  classical
  let u := unitJumpTimeCover r Z
  let w := fun k => stepPath (t k).increments (B k)
  have hu : 0 < pathJump Z u := hr.2.2.1
  have hm := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  let Eligible (k : ℕ) (j : Fin (q k)) :=
    pathJump Z u / 2 < pathJump (w k) (matchedVertexTime j)
  have hE : ∀ᶠ k in atTop, ∃ j, matchedVertexTime j = σ k u ∧ Eligible k j := by
    filter_upwards [hm.2.2.2.eventually (Ioi_mem_nhds (half_lt_self hu))] with k hk
    obtain ⟨j, hj⟩ := exists_matchedVertexTime_of_jump
      ((t k).length_increments.trans (ht k)) (by rw [← ht k]; exact (t k).size_pos)
      ((half_pos hu).trans hk)
    refine ⟨j, hj, ?_⟩
    change pathJump Z u / 2 < pathJump (w k) (matchedVertexTime j)
    rwa [hj]
  obtain ⟨N, hN⟩ := eventually_atTop.mp hE
  let i (k : ℕ) : Fin (q k) :=
    if hk : N ≤ k then (hN k hk).choose else ⟨0, by rw [← ht k]; exact (t k).size_pos⟩
  have hispec : ∀ᶠ k in atTop, matchedVertexTime (i k) = σ k u ∧ Eligible k (i k) := by
    filter_upwards [eventually_ge_atTop N] with k hk
    simpa only [i, dite_eq_left hk] using (hN k hk).choose_spec
  have hitime : Tendsto (fun k => matchedVertexTime (i k)) atTop (𝓝 u) :=
    hm.1.congr' (hispec.mono fun _ h => h.1.symm)
  have hnone : ¬ ∃ᶠ k in atTop, ∃ j, Eligible k j ∧
      dist (matchedVertexTime j) u ≤ dist (matchedVertexTime (i k)) u ∧ j ≠ i k := by
    intro hfail
    obtain ⟨φ, hφ, hφfail⟩ := extraction_of_frequently_atTop hfail
    choose j hj hnear hne using hφfail
    have hφσ : JumpAligned (fun k => w (φ k)) Z (fun k => σ (φ k)) :=
      ⟨hσ.1.comp hφ.tendsto_atTop, hσ.2.comp hφ.tendsto_atTop⟩
    have hjtime : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 u) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hitime.comp hφ.tendsto_atTop) ε hε] with k hk
      exact (hnear k).trans_lt hk
    have hjlarge : ∀ᶠ k in atTop,
        pathJump Z u / 2 ≤ |pathJump (w (φ k)) (matchedVertexTime (j k))| :=
      Eventually.of_forall fun k => (hj k).le.trans (le_abs_self _)
    have hjmatch := (macroscopic_jump_eventually_matched hφσ _ u _
      (half_pos hu) hjtime hjlarge).2
    have hnevent : ∀ᶠ k : ℕ in atTop, False := by
      filter_upwards [hjmatch, hφ.tendsto_atTop.eventually hispec] with k hk hki
      exact hne k (matchedVertexTime_injective (hk.trans hki.1.symm))
    obtain ⟨_, hf⟩ := hnevent.exists
    exact hf
  refine ⟨i, hispec.mono (fun _ h => h.1), ?_⟩
  filter_upwards [hispec, not_frequently.mp hnone] with k hk hnear
  have hunique (j : Fin (q k)) (hj : Eligible k j)
      (hd : dist (matchedVertexTime j) u ≤ dist (matchedVertexTime (i k)) u) : j = i k := by
    by_contra h
    exact hnear ⟨j, hj, hd, h⟩
  refine (nearestJumpCandidate_eq_some_iff Z (w k) r (i k)).mpr ⟨hr, ⟨hk.2, ?_⟩, ?_⟩
  · intro j hj
    by_contra! h
    exact (ne_of_lt h) (congrArg (fun j => dist (matchedVertexTime j) u)
      (hunique j hj h.le))
  · rintro j hj ⟨he, hclosest⟩
    exact hj.ne (hunique j he (hclosest (i k) hk.2))

/-- One measurable enumeration and selector serve all limit paths and walk sequences.
For convergent Łukasiewicz walks, each interior positive jump has a macroscopic index sequence,
and every such sequence at that jump is eventually selected. The positivity of the norming
sequence `B` is not used by the proof; it is kept as the positive-scaling domain of the
walk normalization. -/
private theorem eventuallyMatchedJumpSelection (q : ℕ → ℕ) :
    (∀ r, Measurable (unitJumpTimeCover r) ∧
      MeasurableSet {Z | IsEnumeratedPositiveJump Z r}) ∧
    (∀ Z s, 0 < s → s < 1 → 0 < pathJump Z s →
      ∃! r, IsEnumeratedPositiveJump Z r ∧ unitJumpTimeCover r Z = s) ∧
    (∀ r k, @Measurable _ _ _ (⊤ : MeasurableSpace (Option (Fin (q k))))
      (fun p => matchedJumpSelection (q := q) p r k)) ∧
    (∀ p k r r' j, matchedJumpSelection (q := q) p r k = some j →
      matchedJumpSelection (q := q) p r' k = some j → r = r') ∧
    ∀ (Z : D 1 ℝ) (t : ℕ → PlaneTree) (B : ℕ → ℝ), (∀ k, (t k).size = q k) →
      Tendsto q atTop atTop → (_hB : ∀ k, 0 < B k) → Tendsto B atTop atTop →
      let w := fun k => stepPath (t k).increments (B k)
      Tendsto w atTop (𝓝 Z) → ∀ r, IsEnumeratedPositiveJump Z r →
        let u := unitJumpTimeCover r Z
        let degreeRatio := fun (i : (k : ℕ) → Fin (q k)) k =>
          ((t k).degrees.getD (i k).1 0 : ℝ) / B k
        (∃ i : (k : ℕ) → Fin (q k),
          Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) ∧
          Tendsto (degreeRatio i) atTop (𝓝 (pathJump Z u))) ∧
        ∀ (i : (k : ℕ) → Fin (q k)) (c : ℝ), 0 < c →
          Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) →
          Tendsto (degreeRatio i) atTop (𝓝 c) →
          ∀ᶠ k in atTop, matchedJumpSelection (Z, w) r k = some (i k) := by
  refine ⟨fun r => ⟨unitJumpTimeCover_spec.1 r, measurableSet_isEnumeratedPositiveJump r⟩,
    existsUnique_enumeratedJump, measurable_matchedJumpSelection q,
    matchedJumpSelection_inj, ?_⟩
  intro Z t B ht hqtop hB hBtop
  dsimp only
  intro hwalk r hr
  let u := unitJumpTimeCover r Z
  let w := fun k => stepPath (t k).increments (B k)
  have hu : 0 < pathJump Z u := hr.2.2.1
  obtain ⟨σ, hσ⟩ := exists_jumpAligned hwalk
  obtain ⟨i, hi, hnearest⟩ := eventually_nearestJumpCandidate_of_alignment Z t B ht σ hσ r hr
  have htend := (finite_jump_matching hσ {u} (by simpa using hu.ne')).2.1 u (by simp)
  have hqR : Tendsto (fun k => (q k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqtop
  have hmesh : Tendsto (fun k => (1 : ℝ) / q k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hqR
  have hinv : Tendsto (fun k => (1 : ℝ) / B k) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hBtop
  have htime : Tendsto (fun k => matchedVertexTime (i k)) atTop (𝓝 u) :=
    htend.1.congr' (hi.mono fun _ h => h.symm)
  have hbefore : Tendsto (fun k => ((i k).1 : ℝ) / q k) atTop (𝓝 (u : ℝ)) := by
    have h := (tendsto_subtype_rng.mp htime).sub hmesh
    simp only [sub_zero] at h
    apply h.congr
    intro k
    change (((i k).1 : ℝ) + 1) / q k - 1 / q k = _
    rw [add_div, add_sub_cancel_right]
  have hjump (j : (k : ℕ) → Fin (q k)) (k : ℕ) :
      pathJump (w k) (matchedVertexTime (j k)) =
        ((t k).degrees.getD (j k).1 0 : ℝ) / B k - 1 / B k := by
    rw [stepPath_jump_at_matchedVertexTime (t k) (ht k), sub_div]
  have hratio : Tendsto (fun k => ((t k).degrees.getD (i k).1 0 : ℝ) / B k)
      atTop (𝓝 (pathJump Z u)) := by
    have h := htend.2.2.2.add hinv
    simp only [add_zero] at h
    apply h.congr'
    filter_upwards [hi] with k hk
    rw [← hk, hjump, sub_add_cancel]
  have hnoEarlier (m : Fin r) :
      ∀ᶠ k in atTop, nearestJumpCandidate Z (w k) m.1 ≠ some (i k) := by
    by_cases hm : IsEnumeratedPositiveJump Z m.1
    · obtain ⟨j, hj, hjnearest⟩ :=
        eventually_nearestJumpCandidate_of_alignment Z t B ht σ hσ m.1 hm
      filter_upwards [hi, hj, hjnearest] with k hik hjk hnk heq
      rw [hnk] at heq
      have hij := Option.some.inj heq
      rw [hij] at hjk
      exact hr.2.2.2 m.1 m.2 ((σ k).injective (hjk.symm.trans hik))
    · exact Eventually.of_forall fun k hk =>
        hm ((nearestJumpCandidate_eq_some_iff Z (w k) m.1 (i k)).mp hk).1
  have hsel : ∀ᶠ k in atTop, matchedJumpSelection (Z, w) r k = some (i k) := by
    filter_upwards [hnearest, Filter.eventually_all.mpr hnoEarlier] with k hk hno
    exact (matchedJumpSelection_eq_some_iff (Z, w) r k (i k)).mpr
      ⟨hk, fun m hm => hno ⟨m, hm⟩⟩
  refine ⟨⟨i, hbefore, hratio⟩, ?_⟩
  intro j c hc hjtime hjratio
  have hjtime' : Tendsto (fun k => matchedVertexTime (j k)) atTop (𝓝 u) := by
    apply tendsto_subtype_rng.mpr
    have h := hjtime.add hmesh
    simp only [add_zero] at h
    apply h.congr
    intro k
    change ((j k).1 : ℝ) / q k + 1 / q k = (((j k).1 : ℝ) + 1) / q k
    rw [add_div]
  have hjumps : Tendsto (fun k => pathJump (w k) (matchedVertexTime (j k))) atTop (𝓝 c) := by
    simpa only [hjump, sub_zero] using hjratio.sub hinv
  have hjlarge : ∀ᶠ k in atTop, c / 2 ≤ |pathJump (w k) (matchedVertexTime (j k))| := by
    filter_upwards [hjumps.eventually (Ioi_mem_nhds (half_lt_self hc))] with k hk
    exact hk.le.trans (le_abs_self _)
  have hjmatch := (macroscopic_jump_eventually_matched hσ _ u _ (half_pos hc)
    hjtime' hjlarge).2
  filter_upwards [hsel, hi, hjmatch] with k hk hik hjk
  rw [hk, matchedVertexTime_injective (hik.trans hjk.symm)]

end

end BGW.Laminations
