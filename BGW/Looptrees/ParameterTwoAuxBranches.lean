/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Looptrees.ExcursionCoding
import BGW.Looptrees.ExcursionCodingAux
public import BGW.Looptrees.ParameterTwoAuxEvaluation
public import BGW.Skorokhod.Jump
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The two ancestral branches

Exhaustion identifies the sum of strict descendant coordinates with the corresponding
drop from the terminal value to the ancestral infimum. At the common ancestor a single
jump bounds the extra error.
-/

open MeasureTheory Set Filter
open scoped ENNReal
open BGW.Skorokhod

namespace BGW.Looptrees.LooptreeBrownianLimit

private theorem coord_eq_at_ancestor (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {r a t : unitInterval} (hat : excursionAncestor f a t) (hra : r < a) :
    excursionTotalCoord f r t = excursionTotalCoord f r a := by
  rw [excursionTotalCoord_eq_if_aux f hf, excursionTotalCoord_eq_if_aux f hf]
  have hiff : excursionAncestor f r t ↔ excursionAncestor f r a :=
    ⟨fun h => excursionAncestor_chain f hf r a t h hat hra.le,
      fun h => excursionAncestor_trans f hf r a t h hat⟩
  rw [hiff]
  split_ifs with h
  · unfold excursionAncestorCoord
    rw [excursionInf_eq_of_ancestor_chain_aux f hf (hiff.mpr h) hat hra]
  · rfl

/-- The two branches account for the coding distance through their strict descendant sums. -/
public theorem hasSum_strict_descendant_coord (f : D 1 ℝ) (hf : IsLoopExcursion f)
    (hE : ExcursionExhaustion f) {a t : unitInterval} (hat : excursionAncestor f a t) :
    HasSum (fun r : unitInterval => if a < r then excursionTotalCoord f r t else 0)
      (f t - excursionInf f a t) := by
  classical
  have hpre := (excursionExhaustion_iff_left f hf).mp hE a
  have ha := hasSum_ite_eq a (excursionTotalCoord f a t)
  have hsum := (hE t).sub (hpre.add ha)
  convert hsum using 1
  · funext r
    rcases lt_trichotomy r a with hr | rfl | hr
    · simp [hr, hr.ne, hr.not_gt, coord_eq_at_ancestor f hf hat hr]
    · simp
    · simp [hr, hr.ne', hr.not_gt]
  · rw [(excursionTotalCoord_spec f hf a t).2.1 hat, excursionAncestorCoord]
    ring

/-- The signed error on the strict ancestral line above a chosen ancestor. Its intended domain is
a loop excursion `f` with `excursionAncestor f a t`. Outside that domain it retains the inherited
`sInf` default on an empty interval and the `tSum` default zero for a nonsummable family. -/
@[expose] public noncomputable def loopBranchError (f : D 1 ℝ) (a t : unitInterval) : ℝ :=
  excursionLoopDist0 f a t - (f t - excursionInf f a t) / 2

/-- The pair error is bounded by the errors of the two strict branches and half the common
ancestor's jump. -/
public theorem abs_pair_error_le_branch_errors (f : D 1 ℝ) (hf : IsLoopExcursion f)
    {s t : unitInterval} (hst : s < t) :
    let a := excursionLCA f s t
    |excursionLoopDist f s t -
      (f s + f t - 2 * excursionInf f (min s t) (max s t)) / 2| ≤
      |loopBranchError f a s| + |loopBranchError f a t| + excursionJump f a / 2 := by
  dsimp only
  let a := excursionLCA f s t
  obtain ⟨has, hat, _⟩ := excursionLCA_spec f hf s t
  let x := excursionAncestorCoord f a s
  let y := excursionAncestorCoord f a t
  let J := excursionJump f a
  have hx := excursionAncestorCoord_mem f hf a s has
  have hy := excursionAncestorCoord_mem f hf a t hat
  have hxy : y ≤ x := sub_le_sub_right
    (excursionInf_antitone_right_aux f hf has.1 hst.le) _
  have hgap : x - y ≤ J := by linarith [hx.2, hy.1]
  have hc := (loopCircleDist_laws J (hy.1.trans hy.2) x y y hx hy hy).1
  have hle := (loopCircleDist_laws J (hy.1.trans hy.2) x y y hx hy hy).2.2.2.2
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hle
  have hsingle : |loopCircleDist J x y - (x - y) / 2| ≤ J / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [min_eq_left hst.le, max_eq_right hst.le, excursionLoopDist_eq_lca f hf s t]
  change |loopCircleDist J x y + excursionLoopDist0 f a s + excursionLoopDist0 f a t -
      (f s + f t - 2 * excursionInf f s t) / 2| ≤
    |loopBranchError f a s| + |loopBranchError f a t| + J / 2
  have heq : loopCircleDist J x y + excursionLoopDist0 f a s + excursionLoopDist0 f a t -
      (f s + f t - 2 * excursionInf f s t) / 2 =
      loopBranchError f a s + loopBranchError f a t +
      (loopCircleDist J x y - (x - y) / 2) := by
    have hi : excursionInf f a t = excursionInf f s t := excursionInf_lca_eq f hf s t hst
    simp only [loopBranchError, x, y, excursionAncestorCoord, hi]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hsingle)


/-- Failure of uniform control along the ancestor line of the sampled time. -/
@[expose] public def branchErrorEvent (ε : ℝ) : Set (D 1 ℝ × unitInterval) :=
  {z | ∃ a, excursionAncestor z.1 a z.2 ∧ ε ≤ |loopBranchError z.1 a z.2|}

/-- The outer measure of the two-time error event is bounded by twice the outer measure of
`branchErrorEvent` at threshold `ε / 3`, plus the measure of the large-jump event. No
measurability assumption on `branchErrorEvent` is needed. -/
public theorem measure_pair_stop_error_le
    (μ : Measure (D 1 ℝ))
    (d : D 1 ℝ → C(unitInterval × unitInterval, ℝ))
    (hμ : ∀ᵐ f ∂μ, IsLoopExcursion f)
    (hd : ∀ f, IsLoopExcursion f → ∀ p, d f p = excursionLoopDist f p.1 p.2)
    {ε : ℝ} (hε : 0 < ε) :
    (μ.prod (volume : Measure (unitInterval × unitInterval)))
        {z | ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2|} ≤
      (μ.prod (volume : Measure unitInterval)) (branchErrorEvent (ε / 3)) +
      (μ.prod (volume : Measure unitInterval)) (branchErrorEvent (ε / 3)) +
      μ {f | 2 * (ε / 3) ≤ maxJump f} := by
  let V : Measure unitInterval := volume
  let P := μ.prod (V.prod V)
  let A := branchErrorEvent (ε / 3)
  let B : Set (D 1 ℝ) := {f | 2 * (ε / 3) ≤ maxJump f}
  let F (z : D 1 ℝ × (unitInterval × unitInterval)) := (z.1, z.2.1)
  let G (z : D 1 ℝ × (unitInterval × unitInterval)) := (z.1, z.2.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hG : Measurable G := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hFmap : Measure.map F P = μ.prod V := by
    change Measure.map (Prod.map id Prod.fst) (μ.prod (V.prod V)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_fst]
    simp [V]
  have hGmap : Measure.map G P = μ.prod V := by
    change Measure.map (Prod.map id Prod.snd) (μ.prod (V.prod V)) = _
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd]
    simp [V]
  have hP : Measure.map Prod.fst P = μ := by simp [P, V]
  have hgood : ∀ᵐ z ∂P, IsLoopExcursion z.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hP.symm ▸ hμ)
  have hbound (f : D 1 ℝ) (hf : IsLoopExcursion f) {s t : unitInterval} (hst : s < t)
      (hs : (f, s) ∉ A) (ht : (f, t) ∉ A) (hj : f ∉ B) :
      |excursionLoopDist f s t - halfExcursionCoding f (s, t)| < ε := by
    let a := excursionLCA f s t
    obtain ⟨has, hat, _⟩ := excursionLCA_spec f hf s t
    have hs' : |loopBranchError f a s| < ε / 3 :=
      lt_of_not_ge fun h => hs ⟨a, has, h⟩
    have ht' : |loopBranchError f a t| < ε / 3 :=
      lt_of_not_ge fun h => ht ⟨a, hat, h⟩
    have hj' : excursionJump f a ≤ maxJump f :=
      (le_max_left _ _).trans (le_ciSup (bddAbove_maxJump f) a)
    have hsmall : maxJump f < 2 * (ε / 3) := lt_of_not_ge hj
    apply (abs_pair_error_le_branch_errors f hf hst).trans_lt
    linarith
  have hincl : {z | ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2|} ≤ᵐ[P]
      (F ⁻¹' A ∪ G ⁻¹' A) ∪ Prod.fst ⁻¹' B := by
    filter_upwards [hgood] with z hz herr
    by_contra h
    have hs : (z.1, z.2.1) ∉ A := fun H => h (Or.inl (Or.inl H))
    have ht : (z.1, z.2.2) ∉ A := fun H => h (Or.inl (Or.inr H))
    have hj : z.1 ∉ B := fun H => h (Or.inr H)
    change ε ≤ |d z.1 z.2 - halfExcursionCoding z.1 z.2| at herr
    rw [hd z.1 hz] at herr
    rcases lt_trichotomy z.2.1 z.2.2 with hst | heq | hts
    · exact herr.not_gt (hbound z.1 hz hst hs ht hj)
    · simp only [heq, excursionLoopDist_self z.1 hz] at herr
      unfold halfExcursionCoding at herr
      simp only [heq, min_self, max_self, excursionInf_self_aux] at herr
      rw [show z.1 z.2.2 + z.1 z.2.2 - 2 * z.1 z.2.2 = 0 by ring] at herr
      simp at herr
      exact hε.not_ge herr
    · have hsym : halfExcursionCoding z.1 z.2 = halfExcursionCoding z.1 (z.2.2, z.2.1) := by
        simp only [halfExcursionCoding, add_comm, min_comm, max_comm]
      rw [hsym, excursionLoopDist_comm z.1 hz z.2.1 z.2.2] at herr
      exact herr.not_gt (hbound z.1 hz hts ht hs hj)
  calc
    _ ≤ P ((F ⁻¹' A ∪ G ⁻¹' A) ∪ Prod.fst ⁻¹' B) := measure_mono_ae hincl
    _ ≤ P (F ⁻¹' A) + P (G ⁻¹' A) + P (Prod.fst ⁻¹' B) :=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ _ := by
      have hf := Measure.le_map_apply (μ := P) hF.aemeasurable A
      have hg := Measure.le_map_apply (μ := P) hG.aemeasurable A
      have hb := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable B
      rw [hFmap] at hf
      rw [hGmap] at hg
      rw [hP] at hb
      exact add_le_add (add_le_add hf hg) hb

end BGW.Looptrees.LooptreeBrownianLimit
