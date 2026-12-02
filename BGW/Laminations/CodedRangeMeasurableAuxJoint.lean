/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW.Laminations.DecoratedFaces
public import BGW.Skorokhod.JumpEnumeration
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import all BGW.Laminations.DecoratedFacesAux
import BGW.Laminations.CadlagApproximationAux
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Joint approximation of special vertices

Rational windows select approximations of the first hitting time. H3 ensures that every window
infimum is attained; this supplies both a lower bound at the true first hit and an upper bound by
an arbitrarily short window containing that hit.
-/

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace
open BGW.Skorokhod

namespace BGW.Laminations

noncomputable section

open DecoratedFaces

namespace CodedRangeMeasurableJoint

private abbrev SpecialInput := D 1 ℝ × (unitInterval × unitInterval)

private noncomputable def clampRat (q : ℚ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (q : ℝ)

private noncomputable def specialLevel (p : SpecialInput) : ℝ :=
  p.1 p.2.1 - (p.1 p.2.1 - Function.leftLim p.1 p.2.1) * (p.2.2 : ℝ)

private theorem measurable_specialLevel : Measurable specialLevel := by
  have heval : Measurable (fun p : SpecialInput => p.1 p.2.1) :=
    measurable_eval₂.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hleft : Measurable (fun p : SpecialInput => Function.leftLim p.1 p.2.1) :=
    measurable_unitLeftLim.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hx : Measurable (fun p : SpecialInput => (p.2.2 : ℝ)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact heval.sub ((heval.sub hleft).mul hx)

private theorem measurable_windowInf (a b : ℝ) :
    Measurable (fun Z : D 1 ℝ => cadlagWindowInf Z a b) := by
  let J : Set unitInterval := {t | (t : ℝ) ∈ Set.Icc a b}
  have hJ : J.OrdConnected := by
    constructor
    intro x hx y hy z hz
    change a ≤ (z : ℝ) ∧ (z : ℝ) ≤ b
    have hxz : (x : ℝ) ≤ z := by exact_mod_cast hz.1
    have hzy : (z : ℝ) ≤ y := by exact_mod_cast hz.2
    exact ⟨hx.1.trans hxz, hzy.trans hy.2⟩
  have heq (Z : D 1 ℝ) : cadlagWindowInf Z a b = ⨅ t : J, Z t := by
    rw [cadlagWindowInf, BGW.Skorokhod.unitWindowInf, iInf]
    congr 1
    exact Set.image_eq_range _ _
  simp_rw [heq]
  exact measurable_iInf_eval hJ

/-- The `N`-th rational-window approximation from an arbitrary path, start time and label. -/
private noncomputable def specialPointApprox (N : ℕ) (p : SpecialInput) : unitInterval :=
  min (if p.1 p.2.1 ≤ specialLevel p then p.2.1 else 1)
    (⨅ q : ℚ × ℚ, if p.2.1 ≤ clampRat q.1 ∧ clampRat q.1 ≤ clampRat q.2 ∧
      (0 : ℝ) ≤ q.1 ∧ (q.2 : ℝ) ≤ 1 ∧ (q.1 : ℝ) ≤ q.2 ∧
      (q.2 : ℝ) - q.1 < 1 / (N + 1 : ℕ) ∧
      cadlagWindowInf p.1 (q.1 : ℝ) (q.2 : ℝ) ≤ specialLevel p then clampRat q.2 else 1)

private theorem measurable_specialPointApprox (N : ℕ) :
    Measurable (specialPointApprox N) := by
  apply Measurable.min
  · apply Measurable.ite _ (by fun_prop) measurable_const
    exact measurableSet_le (measurable_eval₂.comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))) measurable_specialLevel
  · apply Measurable.iInf
    rintro ⟨a, b⟩
    apply Measurable.ite _ measurable_const measurable_const
    have hu : Measurable (fun p : SpecialInput => p.2.1) := measurable_fst.comp measurable_snd
    have h₁ : MeasurableSet {p : SpecialInput | p.2.1 ≤ clampRat a} :=
      measurableSet_le hu measurable_const
    have h₂ : MeasurableSet {p : SpecialInput |
        cadlagWindowInf p.1 (a : ℝ) (b : ℝ) ≤ specialLevel p} :=
      measurableSet_le ((measurable_windowInf (a : ℝ) (b : ℝ)).comp measurable_fst)
        measurable_specialLevel
    by_cases hab : clampRat a ≤ clampRat b ∧ (0 : ℝ) ≤ a ∧
        (b : ℝ) ≤ 1 ∧ (a : ℝ) ≤ b ∧
        (b : ℝ) - a < 1 / (N + 1 : ℕ)
    · have heq : {p : SpecialInput | p.2.1 ≤ clampRat a ∧ clampRat a ≤ clampRat b ∧
          (0 : ℝ) ≤ a ∧ (b : ℝ) ≤ 1 ∧ (a : ℝ) ≤ b ∧
          (b : ℝ) - a < 1 / (N + 1 : ℕ) ∧
          cadlagWindowInf p.1 (a : ℝ) (b : ℝ) ≤ specialLevel p} =
          {p | p.2.1 ≤ clampRat a} ∩
            {p | cadlagWindowInf p.1 (a : ℝ) (b : ℝ) ≤ specialLevel p} := by
        ext p
        simp only [Set.mem_ofPred_eq, mem_inter_iff]
        tauto
      rw [heq]
      exact h₁.inter h₂
    · have he : {p : SpecialInput | p.2.1 ≤ clampRat a ∧ clampRat a ≤ clampRat b ∧
          (0 : ℝ) ≤ a ∧ (b : ℝ) ≤ 1 ∧ (a : ℝ) ≤ b ∧
          (b : ℝ) - a < 1 / (N + 1 : ℕ) ∧
          cadlagWindowInf p.1 (a : ℝ) (b : ℝ) ≤ specialLevel p} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun _ hp => by
          rcases hp with ⟨-, hc, ha0, hb1, hord, hwidth, -⟩
          exact hab ⟨hc, ha0, hb1, hord, hwidth⟩)
      rw [he]
      exact MeasurableSet.empty

private theorem le_specialPointApprox (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (u x : unitInterval) (N : ℕ) :
    jumpLabelPoint Z u x ≤ specialPointApprox N (Z, u, x) := by
  have hne : {r : unitInterval | u ≤ r ∧
      Z r ≤ specialLevel (Z, u, x)}.Nonempty := by
    refine ⟨1, le_top, ?_⟩
    have hZu : 0 ≤ Z u := value_nonneg Z hZ1 hZpos u
    have hleft : 0 ≤ Function.leftLim Z u := leftLim_nonneg Z hZpos u
    have hΔ : 0 ≤ Z u - Function.leftLim Z u := sub_nonneg.mpr (hjump u)
    have hq : 0 ≤ specialLevel (Z, u, x) := by
      dsimp [specialLevel]
      have h₁ := mul_nonneg (sub_nonneg.mpr x.2.2) hZu
      have h₂ := mul_nonneg x.2.1 hleft
      nlinarith
    simpa [specialLevel, hZ1] using hq
  have hbase : jumpLabelPoint Z u x ≤
      if Z u ≤ specialLevel (Z, u, x) then u else 1 := by
    by_cases h : Z u ≤ specialLevel (Z, u, x)
    · simp only [h, ↓reduceIte]
      exact sInf_le ⟨le_rfl, h⟩
    · simp only [h, ↓reduceIte]
      exact le_top
  apply le_min hbase
  apply le_ciInf
  rintro ⟨a, b⟩
  by_cases hc : u ≤ clampRat a ∧ clampRat a ≤ clampRat b ∧
      (0 : ℝ) ≤ a ∧ (b : ℝ) ≤ 1 ∧ (a : ℝ) ≤ b ∧
      (b : ℝ) - a < 1 / (N + 1 : ℕ) ∧
      cadlagWindowInf Z (a : ℝ) (b : ℝ) ≤ specialLevel (Z, u, x)
  · rw [ite_eq_left hc]
    rcases hc with ⟨hua, -, ha0, hb1, hab, -, hwin⟩
    have hca : (clampRat a : ℝ) = (a : ℝ) := by
      simp [clampRat, Set.projIcc_of_mem, ha0, hab.trans hb1]
    have hcb : (clampRat b : ℝ) = (b : ℝ) := by
      simp [clampRat, Set.projIcc_of_mem, ha0.trans hab, hb1]
    have hneWin : {r : unitInterval | (r : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ)}.Nonempty :=
      ⟨clampRat a, show (clampRat a : ℝ) ∈ Set.Icc (a : ℝ) (b : ℝ) by
        rw [hca]
        exact ⟨le_rfl, hab⟩⟩
    obtain ⟨r, hr, hZr⟩ := exists_eq_cadlagWindowInf Z hZ1 hZpos hjump hbefore hneWin
    have har : (clampRat a : ℝ) ≤ (r : ℝ) := by rw [hca]; exact hr.1
    have huar : u ≤ r := hua.trans har
    have hpr : jumpLabelPoint Z u x ≤ r :=
      firstPassage_le_of_mem huar (hZr.le.trans hwin)
    exact hpr.trans (show (r : ℝ) ≤ (clampRat b : ℝ) by rw [hcb]; exact hr.2)
  · rw [ite_eq_right hc]
    exact le_top

private theorem dist_specialPointApprox_le (Z : D 1 ℝ)
    (hZ1 : Z 1 = 0) (hZpos : ∀ t, 0 < t → t < 1 → 0 < Z t)
    (hjump : ∀ t, Function.leftLim Z t ≤ Z t)
    (hbefore : DropsBeforePositiveJump Z) (u x : unitInterval) (N : ℕ) :
    dist (specialPointApprox N (Z, u, x)) (jumpLabelPoint Z u x) ≤ 1 / (N + 1 : ℕ) := by
  let τ : unitInterval := jumpLabelPoint Z u x
  change dist (specialPointApprox N (Z, u, x)) τ ≤ 1 / (N + 1 : ℕ)
  have hhit : Z τ = specialLevel (Z, u, x) :=
    jumpLabelPoint_hit Z hZ1 hZpos hjump u x
  let δ : ℝ := 1 / (N + 1 : ℕ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  by_cases him : Z u ≤ specialLevel (Z, u, x)
  · have hτ : τ = u := by
      apply le_antisymm
      · exact sInf_le ⟨le_rfl, him⟩
      · exact le_jumpLabelPoint Z u x
    have hlow := le_specialPointApprox Z hZ1 hZpos hjump hbefore u x N
    have heq : specialPointApprox N (Z, u, x) = u := by
      apply le_antisymm
      · unfold specialPointApprox
        rw [ite_eq_left him]
        exact min_le_left _ _
      · have hlow' : τ ≤ specialPointApprox N (Z, u, x) := hlow
        simpa only [hτ] using hlow'
    rw [hτ, heq, dist_self]
    positivity
  · have huτ : u < τ := by
      apply lt_of_le_of_ne (le_jumpLabelPoint Z u x)
      intro h
      apply him
      exact ((congrArg Z h).trans hhit).le
    have hexA : ∃ a : ℚ, max (u : ℝ) ((τ : ℝ) - δ / 2) < a ∧
        (a : ℝ) < (τ : ℝ) := by
      apply exists_rat_btwn
      exact max_lt huτ (by linarith)
    obtain ⟨a, ha, haτ⟩ := hexA
    have ha0 : (0 : ℝ) ≤ a := (u.2.1.trans (le_max_left _ _)).trans ha.le
    have ha1 : (a : ℝ) ≤ 1 := haτ.le.trans τ.2.2
    have hca : (clampRat a : ℝ) = (a : ℝ) := by
      simp [clampRat, Set.projIcc_of_mem, ha0, ha1]
    let hi : ℝ := min 1 ((τ : ℝ) + δ / 2)
    have hτhi : (τ : ℝ) ≤ hi := le_min τ.2.2 (by linarith)
    have hexB : ∃ b : ℚ, (τ : ℝ) ≤ b ∧ (0 : ℝ) ≤ b ∧ (b : ℝ) ≤ 1 ∧
        (b : ℝ) ≤ (τ : ℝ) + δ / 2 := by
      by_cases hh : (τ : ℝ) = hi
      · have hione : hi = 1 := by
          change (τ : ℝ) = hi at hh
          rcases min_choice (1 : ℝ) ((τ : ℝ) + δ / 2) with h | h
          · exact h
          · exfalso
            change (τ : ℝ) = min 1 ((τ : ℝ) + δ / 2) at hh
            rw [h] at hh
            linarith
        have hτone : τ = 1 := by
          apply Subtype.ext
          exact hh.trans hione
        have hτone' : (τ : ℝ) = 1 := congrArg Subtype.val hτone
        refine ⟨(1 : ℚ), ?_, by norm_num, by norm_num, ?_⟩
        · exact_mod_cast hτone.le
        · norm_num [hτone']
          positivity
      · have hlt : (τ : ℝ) < hi := lt_of_le_of_ne hτhi hh
        obtain ⟨b, hτb, hbhi⟩ := exists_rat_btwn hlt
        refine ⟨b, hτb.le, τ.2.1.trans hτb.le, hbhi.le.trans (min_le_left _ _), ?_⟩
        exact hbhi.le.trans (min_le_right _ _)
    obtain ⟨b, hτb, hb0, hb1, hbhi⟩ := hexB
    have hcb : (clampRat b : ℝ) = (b : ℝ) := by
      simp [clampRat, Set.projIcc_of_mem, hb0, hb1]
    have hau : u ≤ clampRat a := by
      change (u : ℝ) ≤ (clampRat a : ℝ)
      rw [hca]
      exact (le_max_left _ _).trans ha.le
    have hab : (a : ℝ) ≤ b := haτ.le.trans hτb
    have hwidth : (b : ℝ) - a < δ := by
      have hlo : (τ : ℝ) - δ / 2 < a := (le_max_right _ _).trans_lt ha
      linarith
    have hwin : cadlagWindowInf Z (a : ℝ) (b : ℝ) ≤ specialLevel (Z, u, x) := by
      rw [← hhit]
      exact cadlagWindowInf_le Z (t := τ) ⟨haτ.le, hτb⟩
    have hc : u ≤ clampRat a ∧ clampRat a ≤ clampRat b ∧
        (0 : ℝ) ≤ a ∧ (b : ℝ) ≤ 1 ∧ (a : ℝ) ≤ b ∧
        (b : ℝ) - a < 1 / (N + 1 : ℕ) ∧
        cadlagWindowInf Z (a : ℝ) (b : ℝ) ≤ specialLevel (Z, u, x) := by
      refine ⟨hau, ?_, ha0, hb1, hab, hwidth, hwin⟩
      change (clampRat a : ℝ) ≤ (clampRat b : ℝ)
      rw [hca, hcb]
      exact hab
    have hupper : specialPointApprox N (Z, u, x) ≤ clampRat b := by
      apply (min_le_right _ _).trans
      apply (ciInf_le' _ (a, b)).trans_eq
      rw [ite_eq_left hc]
    have hlow := le_specialPointApprox Z hZ1 hZpos hjump hbefore u x N
    have hlow' : (τ : ℝ) ≤ (specialPointApprox N (Z, u, x) : ℝ) := hlow
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow')]
    have hb : (clampRat b : ℝ) ≤ (τ : ℝ) + δ := by rw [hcb]; linarith
    have hupper' : (specialPointApprox N (Z, u, x) : ℝ) ≤ (clampRat b : ℝ) := hupper
    exact (sub_le_sub hupper' le_rfl).trans (by dsimp [δ] at hb ⊢; linarith)

end CodedRangeMeasurableJoint

end

end BGW.Laminations
