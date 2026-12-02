/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import BGW.Spine.Exploration
import all BGW.Spine.OneEnded

/-!
# Private ray-tail reductions for exploration avoidance

An injective path in a rooted tree eventually consists of outward steps. After rerooting at
the start of this outward tail, the path is an infinite ray. One-endedness therefore reduces
an arbitrary injective path to a tail of a single ray.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open BGW BGW.LocallyFinite

namespace BGW.Spine

open scoped ENNReal Topology unitInterval

private def unitPairLess : Set (unitInterval × unitInterval) := {z | (z.1 : ℝ) < z.2}

private theorem measurableSet_unitPairLess : MeasurableSet unitPairLess :=
  measurableSet_lt (measurable_subtype_coe.comp measurable_fst)
    (measurable_subtype_coe.comp measurable_snd)

private theorem measure_unitPairLess :
    ((volume : Measure unitInterval).prod volume) unitPairLess = 1 / 2 := by
  have hswap : ((volume : Measure unitInterval).prod volume)
      (Prod.swap ⁻¹' unitPairLess) =
      ((volume : Measure unitInterval).prod volume) unitPairLess := by
    calc
      _ = (((volume : Measure unitInterval).prod volume).map Prod.swap) unitPairLess :=
        (Measure.map_apply measurable_swap measurableSet_unitPairLess).symm
      _ = _ := by rw [Measure.prod_swap]
  have hdiag : ((volume : Measure unitInterval).prod volume)
      (Set.diagonal unitInterval) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have hsec (x : unitInterval) : Prod.mk x ⁻¹' Set.diagonal unitInterval = {x} := by
      ext y
      simp [eq_comm]
    simp_rw [hsec, measure_singleton]
    simp
  have hcompl : unitPairLessᶜ = Prod.swap ⁻¹' unitPairLess ∪ Set.diagonal unitInterval := by
    ext z
    rcases z with ⟨x, y⟩
    simp only [Set.mem_compl_iff, unitPairLess, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_preimage, Prod.swap_prod_mk, Set.mem_diagonal_iff]
    constructor
    · intro h
      have hle : (y : ℝ) ≤ x := le_of_not_gt h
      rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr (Subtype.ext heq.symm)
      · exact Or.inl hlt
    · rintro (h | rfl)
      · exact not_lt_of_ge h.le
      · exact lt_irrefl _
  have hdisj : Disjoint (Prod.swap ⁻¹' unitPairLess) (Set.diagonal unitInterval) := by
    rw [Set.disjoint_left]
    intro z hz hzd
    rcases z with ⟨x, y⟩
    simp only [Set.mem_preimage, Prod.swap_prod_mk, unitPairLess, Set.mem_ofPred_eq,
      Set.mem_diagonal_iff] at hz hzd
    exact (lt_irrefl (x : ℝ)) (hzd ▸ hz)
  have hsummed :
      ((volume : Measure unitInterval).prod volume) unitPairLess +
        ((volume : Measure unitInterval).prod volume) (Prod.swap ⁻¹' unitPairLess) = 1 := by
    have hc := measure_add_measure_compl (μ := (volume : Measure unitInterval).prod volume)
      measurableSet_unitPairLess
    rw [hcompl, measure_union hdisj measurableSet_diagonal,
      hdiag, add_zero, measure_univ] at hc
    exact hc
  rw [hswap] at hsummed
  have heq : (2 : ℝ≥0∞) *
      (((volume : Measure unitInterval).prod volume) unitPairLess) = 1 := by
    simpa only [two_mul] using hsummed
  have heq' : ((volume : Measure unitInterval).prod volume) unitPairLess * 2 = 1 := by
    simpa only [mul_comm] using heq
  simpa [div_eq_mul_inv] using ENNReal.eq_inv_of_mul_eq_one_left heq'

private def pairComparison (increasing : Bool) : Set (Fin 2 → unitInterval) :=
  {z | if increasing then (z 0 : ℝ) < z 1 else (z 1 : ℝ) < z 0}

private theorem measurableSet_pairComparison (increasing : Bool) :
    MeasurableSet (pairComparison increasing) := by
  cases increasing <;>
    exact measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply _))
      (measurable_subtype_coe.comp (measurable_pi_apply _))

private theorem measure_pairComparison (increasing : Bool) :
    (Measure.pi fun _ : Fin 2 => (volume : Measure unitInterval))
      (pairComparison increasing) = 1 / 2 := by
  cases increasing
  · have heq : MeasurableEquiv.piFinTwo (fun _ : Fin 2 => unitInterval) ⁻¹'
        (Prod.swap ⁻¹' unitPairLess) = pairComparison false := by
      ext z
      simp [pairComparison, unitPairLess, MeasurableEquiv.piFinTwo]
    rw [← heq, ← Measure.map_apply (MeasurableEquiv.measurable _)
      (measurable_swap measurableSet_unitPairLess),
      (measurePreserving_piFinTwo (fun _ : Fin 2 =>
        (volume : Measure unitInterval))).map_eq]
    calc
      _ = (((volume : Measure unitInterval).prod volume).map Prod.swap) unitPairLess :=
        (Measure.map_apply measurable_swap measurableSet_unitPairLess).symm
      _ = ((volume : Measure unitInterval).prod volume) unitPairLess := by
        rw [Measure.prod_swap]
      _ = 1 / 2 := measure_unitPairLess
  · have heq : MeasurableEquiv.piFinTwo (fun _ : Fin 2 => unitInterval) ⁻¹'
        unitPairLess = pairComparison true := by
      ext z
      simp [pairComparison, unitPairLess, MeasurableEquiv.piFinTwo]
    rw [← heq, ← Measure.map_apply (MeasurableEquiv.measurable _)
      measurableSet_unitPairLess,
      (measurePreserving_piFinTwo (fun _ : Fin 2 =>
        (volume : Measure unitInterval))).map_eq,
      measure_unitPairLess]

private def comparisonCylinder {m : ℕ} (e : Fin m × Fin 2 → Address) (increasing : Bool) :
    Set (EdgeMarks unitInterval) :=
  {ℓ | ∀ i, (if increasing then ((ℓ (e (i, 0)) : ℝ) < ℓ (e (i, 1)))
    else ((ℓ (e (i, 1)) : ℝ) < ℓ (e (i, 0))))}

private theorem measurableSet_comparisonCylinder {m : ℕ} (e : Fin m × Fin 2 → Address)
    (increasing : Bool) : MeasurableSet (comparisonCylinder e increasing) := by
  unfold comparisonCylinder
  cases increasing <;> measurability

private theorem measure_comparisonCylinder {m : ℕ} {e : Fin m × Fin 2 → Address}
    (he : Function.Injective e) (increasing : Bool) :
    unitIidEdgeMarkLaw.toMeasure (comparisonCylinder e increasing) = (1 / 2) ^ m := by
  let F := fun (ℓ : EdgeMarks unitInterval) (i : Fin m) (j : Fin 2) => ℓ (e (i, j))
  let S := fun (ℓ : EdgeMarks unitInterval) (p : Fin m × Fin 2) => ℓ (e p)
  have hF : Measurable F := by fun_prop
  have hS : Measurable S := by fun_prop
  have hmap : unitIidEdgeMarkLaw.toMeasure.map F =
      Measure.pi (fun _ : Fin m => Measure.pi (fun _ : Fin 2 =>
        (volume : Measure unitInterval))) := by
    change Measure.map F (Measure.infinitePi (fun _ : Address =>
      (volume : Measure unitInterval))) = _
    calc
      _ = Measure.map (fun z (i : Fin m) (j : Fin 2) => z (i, j))
          (Measure.map S (Measure.infinitePi (fun _ : Address =>
            (volume : Measure unitInterval)))) := by
        rw [Measure.map_map (by fun_prop) hS]
        rfl
      _ = _ := by
        rw [Measure.map_infinitePi_infinitePi_of_inj he]
        change Measure.map (MeasurableEquiv.curry (Fin m) (Fin 2) unitInterval)
          (Measure.infinitePi (fun _ : Fin m × Fin 2 =>
            (volume : Measure unitInterval))) = _
        calc
          _ = Measure.infinitePi (fun _ : Fin m => Measure.infinitePi
              (fun _ : Fin 2 => (volume : Measure unitInterval))) :=
            Measure.infinitePi_map_curry (fun _ : Fin m => fun _ : Fin 2 =>
              (volume : Measure unitInterval))
          _ = _ := by rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi]
  have hset : F ⁻¹' (Set.univ.pi fun _ : Fin m => pairComparison increasing) =
      comparisonCylinder e increasing := by
    ext ℓ
    simp [F, comparisonCylinder, pairComparison]
  rw [← hset, ← Measure.map_apply hF (MeasurableSet.pi (Set.countable_univ)
    (fun _ _ => measurableSet_pairComparison _)), hmap, Measure.pi_pi]
  simp only [measure_pairComparison, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private def rayLabel (ℓ : EdgeMarks unitInterval) (r : ℕ → ℕ) (n : ℕ) : ℝ :=
  ℓ (rayAddress r (n + 1))

private def rayBad (increasing : Bool) (ℓ : EdgeMarks unitInterval)
    (r : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ n, if increasing then rayLabel ℓ r (b + n) < rayLabel ℓ r (b + n + 1)
    else rayLabel ℓ r (b + n + 1) < rayLabel ℓ r (b + n)

private def rayPair (r : ℕ → ℕ) (b : ℕ) {m : ℕ} (p : Fin m × Fin 2) : Address :=
  rayAddress r (b + 2 * p.1.val + p.2.val + 1)

private theorem rayPair_injective (r : ℕ → ℕ) (b : ℕ) (m : ℕ) :
    Function.Injective (rayPair r b : Fin m × Fin 2 → Address) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have hl := congrArg List.length h
  simp only [rayPair, rayAddress_length] at hl
  have hij : i.val = i'.val ∧ j.val = j'.val := by omega
  exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)

private theorem measure_rayBad (increasing : Bool) (r : ℕ → ℕ) (b : ℕ) :
    unitIidEdgeMarkLaw.toMeasure {ℓ | rayBad increasing ℓ r b} = 0 := by
  let E := fun m : ℕ => comparisonCylinder (rayPair r b : Fin m × Fin 2 → Address) increasing
  have hE (m : ℕ) : MeasurableSet (E m) := measurableSet_comparisonCylinder _ _
  have hpow (m : ℕ) : unitIidEdgeMarkLaw.toMeasure (E m) = (1 / 2 : ℝ≥0∞) ^ m :=
    measure_comparisonCylinder (rayPair_injective r b m) increasing
  have hanti : Antitone E := by
    intro m n hmn ℓ hℓ i
    let J : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
    have h := hℓ J
    simpa only [E, comparisonCylinder, rayPair, J] using h
  have hlim : Tendsto (fun m => unitIidEdgeMarkLaw.toMeasure (E m)) atTop (𝓝 0) := by
    simp_rw [hpow]
    exact ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hcont := tendsto_measure_iInter_atTop (μ := unitIidEdgeMarkLaw.toMeasure) (s := E)
    (fun m => (hE m).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hzero : unitIidEdgeMarkLaw.toMeasure (⋂ m, E m) = 0 := by
    apply tendsto_nhds_unique hcont
    simpa only [Function.comp_def] using hlim
  apply measure_mono_null (t := ⋂ m, E m) ?_ hzero
  intro ℓ hℓ
  rw [Set.mem_iInter]
  intro m i
  have h := hℓ (2 * i.val)
  simp only [rayLabel] at h
  simpa [E, comparisonCylinder, rayPair, Nat.add_assoc] using h

private theorem ae_no_rayBad (r : ℕ → ℕ) :
    ∀ᵐ ℓ ∂unitIidEdgeMarkLaw.toMeasure, ∀ increasing b, ¬rayBad increasing ℓ r b := by
  rw [ae_all_iff]
  intro increasing
  rw [ae_all_iff]
  intro b
  exact ae_iff.mpr (by simpa using measure_rayBad increasing r b)

private theorem measurable_rayEvaluation (n : ℕ) :
    Measurable (fun w : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval =>
      (w.2 (rayAddress w.1.2 n) : ℝ)) := by
  intro s hs
  have he : (fun w : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval =>
      (w.2 (rayAddress w.1.2 n) : ℝ)) ⁻¹' s = ⋃ u : Address,
      {w | rayAddress w.1.2 n = u} ∩ {w | (w.2 u : ℝ) ∈ s} := by
    ext w
    simp
  rw [he]
  apply MeasurableSet.iUnion
  intro u
  apply MeasurableSet.inter
  · exact (measurable_rayAddress n).comp (measurable_snd.comp measurable_fst)
      (measurableSet_singleton u)
  · exact (measurable_subtype_coe.comp ((measurable_pi_apply u).comp measurable_snd)) hs

private theorem measurableSet_joint_rayBad (increasing : Bool) (b : ℕ) :
    MeasurableSet {w : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval |
      rayBad increasing w.2 w.1.2 b} := by
  have hm (n : ℕ) := measurableSet_lt (measurable_rayEvaluation (b + n + 1))
    (measurable_rayEvaluation (b + n + 1 + 1))
  have hm' (n : ℕ) := measurableSet_lt (measurable_rayEvaluation (b + n + 1 + 1))
    (measurable_rayEvaluation (b + n + 1))
  cases increasing
  · apply MeasurableSet.congr (MeasurableSet.iInter hm')
    ext w
    simp [rayBad, rayLabel]
  · apply MeasurableSet.congr (MeasurableSet.iInter hm)
    ext w
    simp [rayBad, rayLabel]

private theorem treeAdjacent_ray {T : Tree} {r : ℕ → ℕ} (hr : IsInfiniteRay T r) (n : ℕ) :
    TreeAdjacent T (rayAddress r n) (rayAddress r (n + 1)) := by
  refine ⟨hr n, hr (n + 1), Or.inr ⟨?_, ?_⟩⟩
  · simp [rayAddress]
  · simp [rayAddress]

private theorem edgeLabel_ray {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hr : IsInfiniteRay x.1 r) (n : ℕ) :
    edgeLabel x (rayAddress r n) (rayAddress r (n + 1)) = x.2 (rayAddress r (n + 1)) := by
  rw [edgeLabel, ite_eq_left (treeAdjacent_ray hr n), ite_eq_right]
  rintro ⟨hne, heq⟩
  have hl := congrArg List.length heq
  have hpos : 0 < (rayAddress r n).length := List.length_pos_iff.mpr hne
  simp only [List.length_dropLast, rayAddress_length] at hl
  omega

private def rawRayBad (increasing : Bool) (x : EdgeMarkedTree ℝ)
    (r : ℕ → ℕ) (b : ℕ) : Prop :=
  ∀ n, if increasing then x.2 (rayAddress r (b + n + 1)) < x.2 (rayAddress r (b + n + 2))
    else x.2 (rayAddress r (b + n + 2)) < x.2 (rayAddress r (b + n + 1))

private theorem length_eq_add_one_or_of_treeAdjacent {T : Tree} {u v : Address}
    (h : TreeAdjacent T u v) : v.length = u.length + 1 ∨ u.length = v.length + 1 := by
  rcases h.2.2 with huv | hvu
  · right
    have hl := congrArg List.length huv.2
    have hu : 0 < u.length := List.length_pos_iff.mpr huv.1
    simp only [List.length_dropLast] at hl
    omega
  · left
    have hl := congrArg List.length hvu.2
    have hv : 0 < v.length := List.length_pos_iff.mpr hvu.1
    simp only [List.length_dropLast] at hl
    omega

private theorem eq_of_treeAdjacent_of_length_eq {T : Tree} {u v w : Address}
    (hv : TreeAdjacent T u v) (hw : TreeAdjacent T u w)
    (hvl : u.length = v.length + 1) (hwl : u.length = w.length + 1) : v = w := by
  rcases hv.2.2 with huv | hvu
  · rcases hw.2.2 with huw | hww
    · exact huv.2.symm.trans huw.2
    · have hl := congrArg List.length hww.2
      have hpos : 0 < w.length := List.length_pos_iff.mpr hww.1
      simp only [List.length_dropLast] at hl
      omega
  · have hl := congrArg List.length hvu.2
    have hpos : 0 < v.length := List.length_pos_iff.mpr hvu.1
    simp only [List.length_dropLast] at hl
    omega

private theorem length_lt_succ_of_injective_path {T : Tree} {p : ℕ → Address}
    (hinj : Function.Injective p) (hadj : ∀ n, TreeAdjacent T (p n) (p (n + 1)))
    (n : ℕ) (hup : (p n).length < (p (n + 1)).length) :
    (p (n + 1)).length < (p (n + 2)).length := by
  by_contra hnext
  have hlast : (p (n + 1)).length = (p n).length + 1 :=
    (length_eq_add_one_or_of_treeAdjacent (hadj n)).resolve_right (by omega)
  have hfirst : (p (n + 2)).length = (p (n + 1)).length + 1 ∨
      (p (n + 1)).length = (p (n + 2)).length + 1 :=
    length_eq_add_one_or_of_treeAdjacent (hadj (n + 1))
  have hdown : (p (n + 1)).length = (p (n + 2)).length + 1 := by omega
  have heq : p (n + 2) = p n :=
    eq_of_treeAdjacent_of_length_eq (hadj (n + 1))
      ⟨(hadj n).2.1, (hadj n).1, (hadj n).2.2.symm⟩ hdown hlast
  have hne : n + 2 ≠ n := by omega
  exact hne (hinj heq)

private theorem exists_upward_tail {T : Tree} {p : ℕ → Address}
    (hinj : Function.Injective p) (hadj : ∀ n, TreeAdjacent T (p n) (p (n + 1))) :
    ∃ a, ∀ n, (p (a + n)).length + 1 = (p (a + n + 1)).length := by
  have hex : ∃ a, (p a).length < (p (a + 1)).length := by
    by_contra h
    simp only [not_exists, not_lt] at h
    have hdown : ∀ n, (p (n + 1)).length < (p n).length := by
      intro n
      have hle := h n
      have hne := length_eq_add_one_or_of_treeAdjacent (hadj n)
      omega
    have hanti : StrictAnti (fun n => (p n).length) := strictAnti_nat_of_succ_lt hdown
    have hbound : ∀ n, (p n).length + n ≤ (p 0).length := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          have hn : (p (n + 1)).length < (p n).length :=
            hanti (Nat.lt_succ_self n)
          omega
    have := hbound ((p 0).length + 1)
    omega
  obtain ⟨a, ha⟩ := hex
  have ha' : (p a).length + 1 = (p (a + 1)).length := by
    have hlen := length_eq_add_one_or_of_treeAdjacent (hadj a)
    omega
  refine ⟨a, fun n => ?_⟩
  induction n with
  | zero => simpa only [Nat.add_zero] using ha'
  | succ n ih =>
      have hup : (p (a + n)).length < (p (a + n + 1)).length := by omega
      have hnext := length_lt_succ_of_injective_path hinj hadj (a + n) hup
      have hlen := length_eq_add_one_or_of_treeAdjacent (hadj (a + n + 1))
      simp only [Nat.add_assoc, Nat.reduceAdd] at hnext hlen ⊢
      omega

private def lastOrZero (u : Address) : ℕ :=
  if h : u = [] then 0 else u.getLast h

private theorem dropLast_append_lastOrZero {u : Address} (hu : u ≠ []) :
    u.dropLast ++ [lastOrZero u] = u := by
  simpa [lastOrZero, hu] using List.dropLast_append_getLast hu

private def outwardRay (p : ℕ → Address) (a m : ℕ) : ℕ :=
  lastOrZero (p (a + m + 1))

private theorem exists_outwardRay {T : Tree} {p : ℕ → Address}
    (hadj : ∀ n, TreeAdjacent T (p n) (p (n + 1))) {a : ℕ}
    (hup : ∀ n, (p (a + n)).length + 1 = (p (a + n + 1)).length) :
    ∃ s, IsInfiniteRay (subtree T (p a)) s ∧
      ∀ n, p (a + n) = p a ++ rayAddress s n := by
  let s := outwardRay p a
  have hdecomp : ∀ n, p (a + n) = p a ++ rayAddress s n := by
    intro n
    induction n with
    | zero =>
        rw [rayAddress]
        simp
    | succ n ih =>
        have had := hadj (a + n)
        have hlen := length_eq_add_one_or_of_treeAdjacent had
        have hu := hup n
        have hdrop : (p (a + n + 1)).dropLast = p (a + n) := by
          rcases had.2.2 with hnext | hprev
          · have hl := congrArg List.length hnext.2
            have hpos : 0 < (p (a + n)).length := List.length_pos_iff.mpr hnext.1
            simp only [List.length_dropLast] at hl
            omega
          · exact hprev.2
        have hne : p (a + n + 1) ≠ [] := List.length_pos_iff.mp (by omega)
        have hnext : p (a + n + 1) = p (a + n) ++ [s n] := by
          rw [← hdrop]
          change p (a + n + 1) =
            (p (a + n + 1)).dropLast ++ [lastOrZero (p (a + n + 1))]
          exact (dropLast_append_lastOrZero hne).symm
        simp only [Nat.add_succ, rayAddress]
        rw [hnext, ih, List.append_assoc]
  refine ⟨s, ?_, hdecomp⟩
  intro n
  apply ((present_append T (p a) (rayAddress s n)).mp ?_).2
  rw [← hdecomp n]
  exact (hadj (a + n)).1

private theorem exists_ray_eq_tail_of_oneEnded {T : Tree} {p : ℕ → Address}
    (hone : OneEnded T) (hinj : Function.Injective p)
    (hadj : ∀ n, TreeAdjacent T (p n) (p (n + 1))) :
    ∃ r a b, IsInfiniteRay T r ∧ ∀ n, p (a + n) = rayAddress r (b + n) := by
  obtain ⟨a, hup⟩ := exists_upward_tail hinj hadj
  obtain ⟨s, hs, hdecomp⟩ := exists_outwardRay hadj hup
  have hp : Present T (p a) := (hadj a).1
  have hray := isInfiniteRay_prependRay hp hs
  obtain ⟨r, hr, huniq⟩ := hone
  have heq := huniq (prependRay (p a) s) hray
  subst r
  refine ⟨prependRay (p a) s, a, (p a).length, hray, fun n => ?_⟩
  rw [hdecomp n, rayAddress_prependRay_add]

private theorem noMonotone_of_ray_avoidance {x : EdgeMarkedTree ℝ} {r : ℕ → ℕ}
    (hone : OneEnded x.1) (hr : IsInfiniteRay x.1 r)
    (hI : ∀ b, ¬rawRayBad true x r b) (hD : ∀ b, ¬rawRayBad false x r b) :
    NoInfiniteIncreasingPath x ∧ NoInfiniteDecreasingPath x := by
  obtain ⟨s, hs, huniq⟩ := hone
  have hsr := huniq r hr
  subst s
  constructor
  · rintro ⟨p, hp, hpath⟩
    obtain ⟨t, a, b, ht, htail⟩ := exists_ray_eq_tail_of_oneEnded ⟨r, hr, huniq⟩ hp
      (fun n => (hpath n).1)
    have htr := huniq t ht
    subst t
    apply hI b
    intro n
    have hc := (hpath (a + n)).2
    rw [show a + n + 1 = a + (n + 1) by omega, show a + n + 2 = a + (n + 2) by omega,
      htail n, htail (n + 1), htail (n + 2)] at hc
    rw [show b + (n + 1) = b + n + 1 by omega,
      show b + (n + 2) = (b + n + 1) + 1 by omega] at hc
    simp only [edgeLabel_ray hr] at hc
    simpa [rawRayBad, Nat.add_assoc] using hc
  · rintro ⟨p, hp, hpath⟩
    obtain ⟨t, a, b, ht, htail⟩ := exists_ray_eq_tail_of_oneEnded ⟨r, hr, huniq⟩ hp
      (fun n => (hpath n).1)
    have htr := huniq t ht
    subst t
    apply hD b
    intro n
    have hc := (hpath (a + n)).2
    rw [show a + n + 1 = a + (n + 1) by omega, show a + n + 2 = a + (n + 2) by omega,
      htail n, htail (n + 1), htail (n + 2)] at hc
    rw [show b + (n + 1) = b + n + 1 by omega,
      show b + (n + 2) = (b + n + 1) + 1 by omega] at hc
    simp only [edgeLabel_ray hr] at hc
    simpa [rawRayBad, Nat.add_assoc] using hc

private theorem ae_no_rayBad_jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤) :
    ∀ᵐ w ∂(jointLaw μ hm0 hmfin).prod unitIidEdgeMarkLaw.toMeasure,
      ∀ increasing b, ¬rayBad increasing w.2 w.1.2 b := by
  rw [ae_all_iff]
  intro increasing
  rw [ae_all_iff]
  intro b
  apply ae_iff.mpr
  have he : {w : (Tree × (ℕ → ℕ)) × EdgeMarks unitInterval |
      ¬¬rayBad increasing w.2 w.1.2 b} =
      {w | rayBad increasing w.2 w.1.2 b} := by simp
  rw [he]
  apply Measure.measure_prod_null_of_ae_null (measurableSet_joint_rayBad increasing b)
  filter_upwards with z
  exact measure_rayBad increasing z.2 b

private theorem ae_noMonotone_jointLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hm0 : offspringMean μ ≠ 0) (hmfin : offspringMean μ ≠ ⊤)
    (hm : offspringMean μ ≤ 1) (hne : μ {1} ≠ 1) :
    ∀ᵐ w ∂(jointLaw μ hm0 hmfin).prod unitIidEdgeMarkLaw.toMeasure,
      NoInfiniteIncreasingPath (w.1.1, fun u => (w.2 u : ℝ)) ∧
        NoInfiniteDecreasingPath (w.1.1, fun u => (w.2 u : ℝ)) := by
  have hone : ∀ᵐ z ∂jointLaw μ hm0 hmfin, OneEnded z.1 ∧ IsInfiniteRay z.1 z.2 := by
    filter_upwards [(ae_unique_infiniteRay_jointLaw μ hm0 hmfin hm hne).and
      (ae_isInfiniteRay_jointLaw μ hm0 hmfin)] with z hz
    exact ⟨⟨z.2, hz.2, hz.1⟩, hz.2⟩
  have hfst := (MeasureTheory.measurePreserving_fst
    (μ := jointLaw μ hm0 hmfin)
    (ν := unitIidEdgeMarkLaw.toMeasure)).quasiMeasurePreserving.ae hone
  filter_upwards [hfst, ae_no_rayBad_jointLaw μ hm0 hmfin] with w hw hav
  apply noMonotone_of_ray_avoidance hw.1 hw.2
  · intro b hbad
    exact hav true b hbad
  · intro b hbad
    exact hav false b hbad

end BGW.Spine

end
